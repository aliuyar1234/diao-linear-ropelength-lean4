module

public import Diao.Mural

/-! Straighten finitely many disjoint arcs, relative to the boundary
of a triangular chart. The endpoints on the opposite side determine
the directions of the straightened arcs. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Paint.Wedge
open Diagram (Grid)
open Surgery (Sphere)

variable {I : Type} {f : Grid → Sphere} {s : I → ℝ} {p : I → unitInterval → Sphere}

lemma lt : (-1:ℝ) < 1 := by norm_num

lemma ray_zero (a : ℝ) : ray a 0 = 0 := by simp [ray]

lemma origin : (0:Grid) ∈ frontier M := by rw [M,border lt]; simp [cell]

lemma ray_end {u : ℝ} (h : u ∈ Icc (-1:ℝ) 1) : ray u 1 ∈ frontier M :=
  (border lt).mpr ⟨on_ray h (right_mem_Icc.mpr zero_le_one),.inl rfl⟩

lemma ray_core {u : ℝ} (h : u ∈ Ioo (-1:ℝ) 1) (t : unitInterval) (a : t ≠ 0) (b : t ≠ 1) :
    ray u t ∈ interior M := by
  have pos := t.property.1.lt_of_ne (fun e => a (Subtype.ext e.symm))
  exact interior_iff.mpr ⟨t.property.2.lt_of_ne (fun e => b (Subtype.ext e)),
    mul_lt_mul_of_pos_right h.1 pos,mul_lt_mul_of_pos_right h.2 pos⟩

structure Fan (f : Grid → Sphere) (s : I → ℝ) (p : I → unitInterval → Sphere) : Prop where
  cont : ContinuousOn f M
  inj : InjOn f M
  spread : ∀ i, s i ∈ Ioo (-1:ℝ) 1
  curves : ∀ i, Continuous (p i)
  source : ∀ i, p i 0 = f 0
  ends : ∀ i, p i 1 = f (ray (s i) 1)
  inside : ∀ i t, t ≠ 0 → t ≠ 1 → p i t ∈ interior (f '' M)
  apart : ∀ i j t u, p i t = p j u → t = u ∧ (t ≠ 0 → i = j)

namespace Fan
variable (a : Fan f s p)

include a

lemma on_arc (i t) : p i t ∈ f '' M := by
  by_cases z : t = 0
  · rw [z,a.source]; exact mem_image_of_mem _ ((compact lt).isClosed.frontier_subset origin)
  by_cases e : t = 1
  · rw [e,a.ends]; exact mem_image_of_mem _ (on_ray (Ioo_subset_Icc_self (a.spread i))
      (right_mem_Icc.mpr zero_le_one))
  exact interior_subset (a.inside i t z e)

lemma join (x : frontier M) (i : I) (t : unitInterval) : x.val = ray (s i) t ↔ f x = p i t := by
  by_cases z : t = 0
  · rw [z,a.source,show ((0:unitInterval):ℝ) = 0 from rfl,ray_zero]
    exact (a.inj.eq_iff ((compact lt).isClosed.frontier_subset x.property)
      ((compact lt).isClosed.frontier_subset origin)).symm
  by_cases e : t = 1
  · rw [e,a.ends]
    exact (a.inj.eq_iff ((compact lt).isClosed.frontier_subset x.property)
      (on_ray (Ioo_subset_Icc_self (a.spread i)) (right_mem_Icc.mpr zero_le_one))).symm
  refine iff_of_false (fun h => x.property.2 (h.symm ▸ ray_core (a.spread _) t z e)) (fun h => ?_)
  have bd := (Paint.inside (compact lt) a.cont a.inj).2.subset (mem_image_of_mem _ x.property)
  exact bd.2 (h.symm ▸ a.inside i t z e)

lemma together (i j : I) (t u : unitInterval) : ray (s i) t = ray (s j) u ↔ p i t = p j u := by
  constructor
  · intro h
    obtain rfl : t = u := Subtype.ext (congrArg Prod.fst h)
    by_cases z : t = 0
    · rw [z,a.source,a.source]
    have e := mul_right_cancel₀ (show t.val ≠ 0 from fun n => z (Subtype.ext n))
      (show s i*t.val = s j*t.val from congrArg Prod.snd h)
    have ij := (a.apart i j 1 1 (by rw [a.ends,a.ends,e])).2 one_ne_zero
    rw [ij]
  intro h
  obtain ⟨rfl,k⟩ := a.apart i j t u h
  by_cases z : t = 0
  · simp [z,ray]
  rw [k z]

theorem straighten [Finite I] : ∃ H : Sphere ≃ₜ Sphere, EqOn H id (interior (f '' M))ᶜ ∧
    ∀ i (t : unitInterval), H (f (ray (s i) t)) = p i t := by
  let d : Nodes := ⟨insert (-1) (insert 1 (range s)),((finite_range s).insert _).insert _,
    .inl rfl,.inr (.inl rfl),by
      rintro _ (rfl|rfl|⟨i,rfl⟩)
      · exact left_mem_Icc.mpr lt.le
      · exact right_mem_Icc.mpr lt.le
      exact Ioo_subset_Icc_self (a.spread i)⟩
  let X := (frontier M) ⊕ Σ _ : I, unitInterval
  let _ : CompactSpace (frontier M) := isCompact_iff_compactSpace.mp
    ((compact lt).of_isClosed_subset isClosed_frontier
    (compact lt).isClosed.frontier_subset)
  let _ : CompactSpace X := by unfold X; infer_instance
  let _ : Nonempty Sphere := ⟨f 0⟩
  let g : X → Grid := Sum.elim Subtype.val (fun y => ray (s y.1) y.2)
  let h : X → Sphere := Sum.elim (fun x => f x) (fun y => p y.1 y.2)
  have cg : Continuous g := continuous_subtypeVal.sumElim
    (continuous_sigma_iff.mpr fun _ => by simp only [ray]; fun_prop)
  have sub := (compact lt).isClosed.frontier_subset
  have ch : Continuous h := (a.cont.mono sub).domRestrict.sumElim (continuous_sigma_iff.mpr a.curves)
  have same (x y : X) : g x = g y ↔ h x = h y := by
    rcases x with x|⟨i,t⟩ <;> rcases y with y|⟨j,u⟩
    · exact (a.inj.eq_iff (sub x.property) (sub y.property)).symm
    · exact a.join x j u
    · exact eq_comm.trans ((a.join y i t).trans eq_comm)
    exact a.together i j t u
  have full : range g = d.net ∩ M := by
    refine subset_antisymm (range_subset_iff.mpr ?_) ?_
    · rintro (x|⟨i,t⟩)
      · exact d.web.rim x.property
      exact ⟨.inr ⟨_,.inr (.inr (mem_range_self i)),rfl⟩,
        on_ray (Ioo_subset_Icc_self (a.spread i)) t.property⟩
    rintro x ⟨m,q⟩
    by_cases r : x ∈ frontier M
    · exact ⟨.inl ⟨_,r⟩,rfl⟩
    have n := mt (fun e => (border lt).mpr ⟨q,e⟩) r
    rcases m with e|⟨_,rfl|rfl|⟨i,rfl⟩,e⟩
    · exact (n (.inl e)).elim
    · exact (n (.inr (.inl e))).elim
    · exact (n (.inr (.inr e))).elim
    have t : 0 ≤ x.1 := by linarith [show -1*x.1 ≤ x.2 from q.2.1,show x.2 ≤ 1*x.1 from q.2.2]
    exact ⟨.inr ⟨i,⟨x.1,t,q.1⟩⟩,Prod.ext rfl e.symm⟩
  obtain ⟨F,c,j,all,ev⟩ := factor cg ch full same
  obtain ⟨H,fix,act⟩ := d.web.redraw (convex _ _) a.cont a.inj c j (by
    rw [mapsTo_iff_image_subset,all]
    apply range_subset_iff.mpr
    rintro (x|⟨i,t⟩)
    · exact mem_image_of_mem _ (sub x.property)
    exact a.on_arc _ _) (fun x hx => ev (.inl ⟨x,hx⟩))
  refine ⟨H,fix,fun i t => ?_⟩
  have m := full.subset (mem_range_self (.inr ⟨i,t⟩))
  exact (act ⟨m,m.2⟩).trans (ev _)

#print axioms straighten

end Fan
end Diao.Paint.Wedge
end
