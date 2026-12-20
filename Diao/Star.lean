module

public import Diao.Spherical
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
Choose coordinates in the *original* projection at every crossing. A
closed square of radius four is available even though the lift will be
supported only up to radius three. No diagram-dependent straightening
map in the physical box is being assumed.
-/

@[expose] public section

open Set Function Metric Topology

noncomputable section
namespace Diao.Diagram

open Surgery (Sphere)

abbrev Grid := ℝ × ℝ

def ray (b : Bool) (t : ℝ) : Grid := if b then (0,t) else (t,0)

lemma ray_norm (b t) : ‖ray b t‖ = |t| := by
  cases b <;> simp [ray,Prod.norm_def,Real.norm_eq_abs]

lemma ray_eq {a b s t} (h : ray a s = ray b t) : s = t ∧ (a = b ∨ s = 0) := by
  cases a <;> cases b <;> simp [ray] at * <;> grind

variable {D : Diagram}

structure Star (D : Diagram) (c : D.crossings) where
  land : Grid → Sphere
  emb : IsOpenEmbedding land
  origin : land 0 = D.upper c
  run : Bool → C(ℝ,Space)
  low : run false 0 ∈ D.under
  high : run true 0 ∈ D.over
  axes : ∀ b t, D.upper (run b t) = land (ray b t)
  covers : ∀ b t, |t| ≤ 4 → run b t ∈ D.knot
  only : ∀ x ∈ D.knot, ∀ p, ‖p‖ ≤ 4 → D.upper x = land p → ∃ b t, run b t = x

variable (D)

private theorem interior_visit {x : Space} (hx : x ∈ D.visits) :
    ∃ (i : Fin D.poly.numVertices) (s : ℝ), s ∈ Ioo (0:ℝ) 1 ∧
      D.poly.toPolygon.edgePath ℝ i s = x ∧
      ∀ k, x ∈ D.poly.toPolygon.edgeSet ℝ k → k = i := by
  obtain ⟨i,s,hs,rfl⟩ := Polygon.mem_boundary_iff.mp (D.mem_visits.mp hx).1
  have ne (j) : D.poly.toPolygon.edgePath ℝ i s ≠ D.poly.toPolygon j :=
    fun e => D.regular.apply_notMem_doublePoints j (e ▸ hx)
  refine ⟨i,s,⟨hs.1.lt_of_ne ?_,hs.2.lt_of_ne ?_⟩,rfl,?_⟩
  · rintro rfl; exact ne i (by simp [Polygon.edgePath])
  · rintro rfl; exact ne (finRotate _ i) (by simp [Polygon.edgePath])
  intro k hk
  by_contra diff
  rcases D.poly.isSimple.eq_vertex_of_mem_edgeSet diff hk (Polygon.edgePath_mem_edgeSet i hs)
    with ⟨_,e⟩|⟨_,e⟩ <;> exact ne _ e

private theorem open_axes (x v w : Space) (ind : LinearIndependent ℝ ![v,w,D.d]) :
    IsOpenEmbedding (fun p : Grid => D.upper (x + p.1 • v + p.2 • w)) := by
  have co : Continuous (fun p : Grid => D.upper (x + p.1 • v + p.2 • w)) := by fun_prop
  apply co.isOpenEmbedding_of_injective (E := Grid) (F := Surgery.Plane) _
    (by simp [Grid,Surgery.Plane])
  rintro ⟨s,t⟩ ⟨u,r⟩ eq
  obtain ⟨a,ha⟩ := (foot_eq_iff D.nonzero).mp (D.upper_iff.mp eq)
  rw [Fintype.linearIndependent_iff] at ind
  have rel : ∑ i : Fin 3, ![s-u,t-r,-a] i • ![v,w,D.d] i = 0 := by
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,neg_smul,ha,sub_smul]
    abel
  have h := ind _ rel
  exact Prod.ext (sub_eq_zero.mp (h 0)) (sub_eq_zero.mp (h 1))

private lemma slide (x y z : Space) (h : foot D.d x = foot D.d y) :
    D.upper (x+z) = D.upper (y+z) := by
  rw [D.upper_iff,foot_eq_iff D.nonzero,add_sub_add_right_eq_sub]
  exact (foot_eq_iff D.nonzero).mp h

private theorem raw_star (c : D.crossings) :
    ∃ (e : Grid → Sphere) (g : Bool → C(ℝ,Space)) (r : ℝ),
      IsOpenEmbedding e ∧ e 0 = D.upper c ∧ g false 0 ∈ D.under ∧ g true 0 ∈ D.over ∧
      (∀ b t, D.upper (g b t) = e (ray b t)) ∧ 0 < r ∧
      (∀ b t, |t| ≤ r → g b t ∈ D.knot) ∧
      ∀ x ∈ D.knot, ∀ p, ‖p‖ ≤ r → D.upper x = e p → ∃ b t, g b t = x := by
  obtain ⟨x,hx,ex⟩ := D.signs.1.surjOn c.property
  obtain ⟨y,hy,ey⟩ := D.signs.2.surjOn c.property
  have ne : x ≠ y := fun e => disjoint_left.mp D.separate (e ▸ hx) hy
  obtain ⟨i,s,hs,rfl,ix⟩ := D.interior_visit (D.split.symm ▸ mem_union_left _ hx)
  obtain ⟨j,t,ht,rfl,jy⟩ := D.interior_visit (D.split.symm ▸ mem_union_right _ hy)
  let P := D.poly.toPolygon
  let v := P (finRotate _ i) - P i
  let w := P (finRotate _ j) - P j
  let e (p : Grid) := D.upper (P.edgePath ℝ i s + p.1 • v + p.2 • w)
  have he : IsOpenEmbedding e := D.open_axes _ _ _ (D.transverse hs ht ne (ex.trans ey.symm))
  have origin : e 0 = D.upper c := by simp [e,P,← ex,D.upper_foot]
  let g : Bool → C(ℝ,Space) := fun b => if b then
    ⟨fun a => P.edgePath ℝ j (t+a),by unfold Polygon.edgePath; fun_prop⟩ else
    ⟨fun a => P.edgePath ℝ i (s+a),by unfold Polygon.edgePath; fun_prop⟩
  have axes (b u) : D.upper (g b u) = e (ray b u) := by
    cases b
    · change D.upper (P.edgePath ℝ i (s+u)) = _
      simp [e,ray,Polygon.edgePath_add,v,add_comm]
    change D.upper (P.edgePath ℝ j (t+u)) = _
    simp only [e,ray,ite_true,zero_smul,add_zero,Polygon.edgePath_add,vsub_eq_sub,vadd_eq_add]
    rw [add_comm]; exact D.slide _ _ _ (ey.trans ex.symm)
  let B := ⋃ (k : Fin D.poly.numVertices) (_ : k ≠ i ∧ k ≠ j), P.edgeSet ℝ k
  have closed : IsClosed (D.upper '' B) := by
    have compact : IsCompact B := isCompact_iUnion fun k => isCompact_iUnion fun _ => by
      rw [Polygon.edgeSet_eq_image_edgePath]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    exact (compact.image D.continuous_upper).isClosed
  have outside : e 0 ∉ D.upper '' B := by
    rintro ⟨z,hz,eq⟩
    obtain ⟨k,⟨ki,kj⟩,hk⟩ := mem_iUnion₂.mp hz
    have mem : z ∈ D.knot := mem_iUnion.mpr ⟨k,hk⟩
    rw [origin,← ex,D.upper_foot,D.upper_iff] at eq
    rcases (D.regular.eq_or_eq_or_eq_of_apply_eq hx.1 hy.1 mem (ex.trans ey.symm)
      eq.symm).resolve_left ne with rfl|rfl
    · exact ki (ix k hk)
    exact kj (jy k hk)
  obtain ⟨r,hr,good⟩ := nhds_basis_closedBall.mem_iff.mp
    (he.continuous.continuousAt (closed.isOpen_compl.mem_nhds outside))
  let d := min (min s (1-s)) (min t (1-t))
  have hd : 0 < d := lt_min (lt_min hs.1 (sub_pos.mpr hs.2)) (lt_min ht.1 (sub_pos.mpr ht.2))
  refine ⟨e,g,min r d,he,origin,?_,?_,axes,lt_min hr hd,?_,?_⟩
  · change P.edgePath ℝ i (s+0) ∈ _; rwa [add_zero]
  · change P.edgePath ℝ j (t+0) ∈ _; rwa [add_zero]
  · intro b u hu
    have h := abs_le.mp (le_min_iff.mp hu).2
    unfold d at h
    cases b
    · exact Polygon.mem_boundary_iff.mpr ⟨i,s+u,by simp [mem_Icc]; grind,rfl⟩
    exact Polygon.mem_boundary_iff.mpr ⟨j,t+u,by simp [mem_Icc]; grind,rfl⟩
  intro z hz p hp eq
  obtain ⟨k,u,hu,rfl⟩ := Polygon.mem_boundary_iff.mp hz
  by_cases a : k = i
  · exact ⟨false,u-s,by change P.edgePath ℝ i (s+(u-s)) = _; rw [add_sub_cancel,a]⟩
  by_cases b : k = j
  · exact ⟨true,u-t,by change P.edgePath ℝ j (t+(u-t)) = _; rw [add_sub_cancel,b]⟩
  have ok : p ∈ closedBall 0 r := by rw [mem_closedBall,dist_zero_right]; exact (le_min_iff.mp hp).1
  exact (good ok ⟨_,mem_iUnion₂.mpr ⟨k,⟨a,b⟩,Polygon.edgePath_mem_edgeSet k hu⟩,eq⟩).elim

theorem star (c : D.crossings) {U : Set Sphere} (hu : U ∈ 𝓝 (D.upper c)) :
    ∃ a : D.Star c, ∀ p, ‖p‖ ≤ 4 → a.land p ∈ U := by
  obtain ⟨e,g,r,he,origin,hx,hy,axes,hr,mem,only⟩ := D.raw_star c
  rw [← origin] at hu
  obtain ⟨s,hs,inU⟩ := nhds_basis_closedBall.mem_iff.mp (he.continuous.continuousAt hu)
  let a := min r s / 4
  have pos : 0 < a := by unfold a; positivity
  have bound {t : ℝ} (ht : t ≤ 4) : a*t ≤ min r s := by
    exact (mul_le_mul_of_nonneg_left ht pos.le).trans_eq (div_mul_cancel₀ _ (by norm_num))
  let h (b : Bool) : C(ℝ,Space) := ⟨fun u => g b (a*u),
    (g b).continuous.comp (continuous_const.mul continuous_id)⟩
  have eh : IsOpenEmbedding (fun p : Grid => e (a • p)) :=
    he.comp (Homeomorph.smulOfNeZero a pos.ne').isOpenEmbedding
  refine ⟨⟨_,eh,by rwa [smul_zero],h,?_,?_,?_,?_,?_⟩,?_⟩
  · change g false (a*0) ∈ _; rwa [mul_zero]
  · change g true (a*0) ∈ _; rwa [mul_zero]
  · intro b t
    change D.upper (g b (a*t)) = _
    rw [axes]; cases b <;> simp [ray,Prod.smul_mk]
  · intro b t ht
    exact mem b (a*t) (by rw [abs_mul,abs_of_pos pos]; exact (bound ht).trans (min_le_left _ _))
  · intro x hx p hp eq
    obtain ⟨b,t,rfl⟩ := only x hx (a • p) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]; exact (bound hp).trans (min_le_left _ _)) eq
    exact ⟨b,t/a,by change g b (a*(t/a)) = _; rw [mul_div_cancel₀ _ pos.ne']⟩
  intro p hp
  apply inU (a := a • p)
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos pos]
  exact (bound hp).trans (min_le_right _ _)

#print axioms star

end Diao.Diagram
end
