module

public import Diao.Darts

/-!
The leaves of integer descent need no supplied charts. In particular,
zero crossings and at most two ends on one window is a sufficient
*numerical* test, including when the window contains the point at infinity.
-/

@[expose] public section

open Set Function Topology Metric

noncomputable section
namespace Diao.Material

open Surgery (Sphere)

variable {D : Diagram} {g : D.Guard} (p : Material g) (E : D.Edges p.ends)

theorem tips {i} (m : i ∈ p.bars E) (no : p.size.crossings = 0) :
    E.path i 0 ∈ p.ends ∧ E.path i 1 ∈ p.ends ∧ E.path i 0 ≠ E.path i 1 := by
  let _ : Finite (D.sites p.ends) := E.finite.to_subtype
  have empty : p.active = ∅ := (ncard_eq_zero (D.finite_crossings.inter_of_left _)).mp no
  have hit (b) : p.tip E (b,i) ∈ p.ends := by simpa [empty] using p.vertex E (b,i) m
  refine ⟨hit false,hit true,fun e => ?_⟩
  have a : (false,i) ∈ p.here E (E.path i 0) := ⟨m,rfl⟩
  have b : (true,i) ∈ p.here E (E.path i 0) := ⟨m,e.symm⟩
  exact Bool.false_ne_true (congrArg Prod.fst ((ncard_le_one_iff (toFinite _)).mp
    (p.one E (hit false)).le a b))

theorem simple {i} (ne : E.path i 0 ≠ E.path i 1) : InjOn (D.upper ∘ E.path i) (Icc 0 1) := by
  intro s hs t ht eq
  have e := D.upper_inj (E.closed_sub i (mem_image_of_mem _ hs))
    (E.closed_sub i (mem_image_of_mem _ ht)) eq
  by_cases k : E.path i s ∈ D.crossings ∪ p.ends
  · have ends {u} (hu : u ∈ Icc (0:ℝ) 1) (v : E.path i u ∈ D.crossings ∪ p.ends) : u = 0 ∨ u = 1 :=
      or_iff_not_imp_left.mpr fun h => by_contra fun n => ((E.off_iff i hu).mpr
        ⟨hu.1.lt_of_ne (Ne.symm h),hu.2.lt_of_ne n⟩) v
    rcases ends hs k with rfl|rfl <;> rcases ends ht (e ▸ k) with rfl|rfl <;>
      first | rfl | exact (ne e).elim | exact (ne e.symm).elim
  exact (E.unique_off ((E.off_iff i hs).mp k) ((E.off_iff i ht).mp (e ▸ k)) e).2

private theorem arrange {f : ℝ → Sphere} {u v : Sphere} (cf : ContinuousOn f (Icc 0 1))
    (inj : InjOn f (Icc 0 1)) (ne : u ≠ v) (pos : u = f 0 ∨ u = f 1) (neg : v = f 0 ∨ v = f 1) :
    ∃ j : ℝ → Sphere, ContinuousOn j Paint.strip ∧ InjOn j Paint.strip ∧
      j '' Paint.strip = f '' Icc 0 1 ∧ j 4 = u ∧ j (-4) = v := by
  obtain ⟨d,hd,hu,hv⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ f ((4*d+4)/8) = u ∧ f ((-4*d+4)/8) = v := by
    rcases pos with rfl|rfl <;> rcases neg with rfl|rfl
    · contradiction
    · exact ⟨-1,.inr rfl,by norm_num⟩
    · exact ⟨1,.inl rfl,by norm_num⟩
    contradiction
  let b (t : ℝ) := (t*d+4)/8
  have co : Continuous b := by unfold b; fun_prop
  have good : BijOn b Paint.strip (Icc 0 1) := by
    refine ⟨?_,?_,?_⟩
    · rintro t ⟨lo,hi⟩
      rcases hd with rfl|rfl <;> unfold b <;> constructor <;> linarith
    · intro s _ t _ e
      rcases hd with rfl|rfl <;> unfold b at e <;> linarith
    rintro t ⟨lo,hi⟩
    refine ⟨(8*t-4)*d,?_,?_⟩
    · rcases hd with rfl|rfl <;> constructor <;> linarith
    rcases hd with rfl|rfl <;> unfold b <;> ring
  exact ⟨f ∘ b,cf.comp co.continuousOn good.mapsTo,inj.comp good.injOn good.mapsTo,
    by rw [image_comp,good.image_eq],hu,hv⟩

theorem primitive (hn : 0 < D.n) (lift : g.Lift) (single : p.h = 1)
    (no : p.size.crossings = 0) (few : p.size.ends ≤ 2) :
    Nonempty (Bowl.Disk D lift.v p.U p.r) := by
  obtain ⟨E⟩ := p.edges hn
  obtain ⟨a⟩ := p.fringe single
  let _ : Finite (D.sites p.ends) := E.finite.to_subtype
  have count := p.handshaking E
  have room := p.region single
  by_cases h : p.bars E = ∅
  · refine room.empty a (disjoint_iff_inter_eq_empty.mpr ?_) lift.v
    rw [← p.face E]
    change D.upper '' (⋃ i ∈ p.bars E, E.closedEdge i) = ∅
    simp [h]
  have nonzero := (ncard_pos (s := p.bars E)).mpr (ne_empty_iff_nonempty.mp h)
  obtain ⟨i,eq⟩ := ncard_eq_one.mp (show (p.bars E).ncard = 1 by omega)
  rw [show p.size.ends = 2 by omega] at a
  obtain ⟨_,_,ne⟩ := p.tips E (eq.symm ▸ mem_singleton i) no
  let f := D.upper ∘ E.path i
  have path : f '' Icc 0 1 = p.U ∩ D.upper '' D.knot := by
    rw [← p.face E]
    change f '' Icc 0 1 = D.upper '' (⋃ i ∈ p.bars E, E.closedEdge i)
    simp [eq,f,Diagram.Edges.closedEdge,image_image]
  have hit (k : Fin 2) : a.edge (label k) = f 0 ∨ a.edge (label k) = f 1 := by
    obtain ⟨x,hx,e⟩ := p.end_bij.surjOn (p.point_range.symm.subset
      ⟨a.full.subset (mem_range_self _),(a.marks _).mpr (mem_range_self k)⟩)
    obtain ⟨j,hj,v⟩ := E.endpoint hx (p.shared E hx).1
    obtain rfl : j = i := eq.subset hj
    exact v.imp (fun z => e.symm.trans (congrArg _ z.symm)) (fun z => e.symm.trans (congrArg _ z.symm))
  have diff : a.edge (label 0) ≠ a.edge (label 1) :=
    a.emb.injective.ne (label_inj.ne (by decide))
  obtain ⟨j,cj,ij,all,first,last⟩ := arrange
    (D.continuous_upper.comp (E.continuous_path i)).continuousOn (p.simple E ne) diff (hit 0) (hit 1)
  exact room.chord lift (p.no_core no) a cj ij (all.trans path) first last

theorem isolated (lift : g.Lift) (single : p.h = 1) (c : D.crossings) {s : ℝ}
    (hs : s ∈ Ioc (3:ℝ) 4) (u : p.U = (g.disk c).land '' closedBall 0 s) :
    Nonempty (Bowl.Disk D lift.v p.U p.r) := by
  obtain ⟨a⟩ := p.fringe single
  have bd := (Paint.inside (isCompact_closedBall 0 s) (g.disk c).emb.continuous.continuousOn
    (g.disk c).emb.injective.injOn).2
  rw [frontier_closedBall _ (by linarith [hs.1]),← u] at bd
  rw [← bd] at a
  rw [u]; exact lift.disk c hs a

#print axioms simple
#print axioms primitive
#print axioms isolated

end Diao.Material
end
