module

public import Diao.Mask
import TauCeti.Analysis.Normed.Module.Ball.Radial.OrderIso

/-! Shrink the protected squares before reading back a cut. The change
preserves the actual shadow and can preserve a whole terminal disk. -/

@[expose] public section

open Set Function Topology Metric

noncomputable section
namespace Diao.Diagram.Guard
open Surgery (Sphere)

variable {D : Diagram} (g : D.Guard) {c : D.crossings} {U V K : Set Sphere}

lemma closed (c : D.crossings) (r : ℝ) : IsClosed (g.block c r) :=
  ((isCompact_closedBall _ _).image (g.disk c).emb.continuous).isClosed

lemma squeeze {s : ℝ} (hs : s ∈ Ioo (3:ℝ) 4) (op : IsOpen V) (m : D.upper c ∈ V) :
    ∃ h : Sphere ≃ₜ Sphere, EqOn h id (g.block c s)ᶜ ∧
      (∀ x ∈ g.block c s, h x ∈ D.upper '' D.knot ↔ x ∈ D.upper '' D.knot) ∧
      h '' g.block c 3 ⊆ g.block c 3 ∩ V := by
  let X := g.disk c
  have pos : 0 < s := by linarith [hs.1]
  have near := X.emb.continuous.continuousAt.preimage_mem_nhds
    (op.mem_nhds (show X.land 0 ∈ V from X.origin.symm ▸ m))
  obtain ⟨d,hd,fit⟩ := nhds_basis_closedBall.mem_iff.mp near
  obtain ⟨a,at₃,out⟩ := Paint.interpolate (f := fun _ => min 3 d)
    (finite_singleton (3:ℝ)) (singleton_subset_iff.mpr (show (3:ℝ) ∈ Ioo 0 s from ⟨by norm_num,hs.1⟩))
    (fun _ _ => ⟨lt_min (by norm_num) hd,lt_of_le_of_lt (min_le_left _ _) hs.1⟩)
    (by rintro _ rfl _ rfl h; exact (lt_irrefl _ h).elim)
  have zero : a 0 = 0 := out _ fun u => lt_irrefl _ u.1
  have top : a s = s := out _ fun u => lt_irrefl _ u.2
  let e : Grid ≃ₜ Grid := a.radialHomeomorph zero
  have ball (x : Grid) : e x ∈ closedBall 0 s ↔ x ∈ closedBall 0 s := by
    rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff,show ‖e x‖ = _ from a.norm_radialHomeomorph zero x]
    simpa only [top] using (show a ‖x‖ ≤ a s ↔ ‖x‖ ≤ s from a.le_iff_le)
  have full : e '' closedBall 0 s = closedBall 0 s := by
    ext y; obtain ⟨x,rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image,ball]
  obtain ⟨h,fix,hit⟩ := Paint.replace (isCompact_closedBall 0 s) X.emb.continuous.continuousOn
    X.emb.injective.injOn (X.emb.continuous.comp e.continuous).continuousOn
    (X.emb.injective.comp e.injective).injOn (by rw [image_comp,full]) (by
      intro x _ hx
      rw [← (Paint.inside (isCompact_closedBall _ _) X.emb.continuous.continuousOn
        X.emb.injective.injOn).2,X.emb.injective.mem_set_image,frontier_closedBall _ pos.ne',
        mem_sphere_zero_iff_norm] at hx
      exact congrArg X.land (a.radialHomeomorph_eq_self zero (by rw [hx,top])))
  refine ⟨h,fix.mono (compl_subset_compl.mpr interior_subset),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [hit _ hx,comp_apply]
    by_cases z : x = 0
    · rw [show e x = x from a.radialHomeomorph_eq_self zero (by simp [z,zero])]
    have l := norm_pos_iff.mpr z
    let w : sphere (0:Grid) 1 := ⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg l.le,inv_mul_cancel₀ l.ne'])⟩
    have eq : ‖x‖ • w.val = x := smul_inv_smul₀ l.ne' _
    have eq' : a ‖x‖ • w.val = e x := by
      dsimp only [w,e]; rw [OrderIso.radialHomeomorph_apply,div_eq_mul_inv,mul_smul]
    have al := a.strictMono l; rw [zero] at al
    have b := (mem_closedBall_zero_iff.mp hx).trans hs.2.le
    have b' := (mem_closedBall_zero_iff.mp ((ball x).mpr hx)).trans hs.2.le
    rw [show ‖e x‖ = _ from a.norm_radialHomeomorph zero x] at b'
    exact (eq' ▸ X.directions al b' w).trans (eq ▸ X.directions l b w).symm
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [hit _ (closedBall_subset_closedBall hs.1.le hx),comp_apply]
  have b : ‖e x‖ ≤ min 3 d := (a.norm_radialHomeomorph zero x).trans_le
    ((a.monotone (mem_closedBall_zero_iff.mp hx)).trans_eq (at₃ (mem_singleton _)))
  exact ⟨⟨_,mem_closedBall_zero_iff.mpr (le_min_iff.mp b).1,rfl⟩,
    fit (mem_closedBall_zero_iff.mpr (le_min_iff.mp b).2)⟩

variable {g}

lemma Buffered.space (h : g.Buffered U) (k : g.Buffered K) (cl : IsClosed K) (m : D.upper c ∈ U) :
    ∃ s ∈ Ioo (3:ℝ) 4, g.block c s ⊆ interior U ∧ (g.block c s ⊆ K ∨ Disjoint (g.block c s) K) := by
  obtain ⟨s,hs,sub⟩ := h.larger m
  have aux (V : Set Sphere) (op : IsOpen V) (fit : g.block c 3 ⊆ V) :
      ∃ t ∈ Ioo (3:ℝ) 4, g.block c t ⊆ interior U ∧ g.block c t ⊆ V := by
    have ev := widen (g.disk c).emb.continuous (by norm_num) op fit
    obtain ⟨t,ht,l,m⟩ := (eventually_mem_nhdsWithin (s := Ioi (3:ℝ)) |>.and
      (eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds hs.1).and ev))).exists
    exact ⟨t,⟨ht,l.trans hs.2⟩,(image_mono (closedBall_subset_closedBall l.le)).trans sub,m⟩
  rcases k c with yes|no
  · obtain ⟨t,l,b,a⟩ := aux _ isOpen_interior yes
    exact ⟨t,l,b,.inl (a.trans interior_subset)⟩
  obtain ⟨t,l,b,a⟩ := aux _ cl.isOpen_compl (subset_compl_iff_disjoint_right.mpr no)
  exact ⟨t,l,b,.inr (subset_compl_iff_disjoint_right.mp a)⟩

theorem Buffered.contract (h : g.Buffered U) (k : g.Buffered K) (cl : IsClosed K)
    {V : D.crossings → Set Sphere} (op : ∀ i, IsOpen (V i))
    (m : ∀ i : D.crossings, D.upper i ∈ U → D.upper i ∈ V i) :
    ∃ H : Sphere ≃ₜ Sphere, EqOn H id (interior U)ᶜ ∧ H '' K = K ∧
      (∀ x, H x ∈ D.upper '' D.knot ↔ x ∈ D.upper '' D.knot) ∧
      ∀ i : D.crossings, D.upper i ∈ U → H '' g.block i 3 ⊆ g.block i 3 ∩ V i := by
  let _ : Finite D.crossings := D.finite_crossings.to_subtype
  let I := {i : D.crossings // D.upper i ∈ U}
  choose s hs sub part using fun i : I => h.space k cl (c := i.val) i.property
  choose e f ink fit using fun i : I => g.squeeze (c := i.val) (hs i) (op i) (m i i.property)
  let W (i : I) := g.block i.val (s i)
  have sep : Pairwise fun i j => Disjoint (W i) (W j) := fun i j n =>
    (g.separate (show i.val ≠ j.val from fun e => n (Subtype.ext e))).mono
      (g.small (hs i).2.le) (g.small (hs j).2.le)
  obtain ⟨F,out,eq⟩ := Paint.combine sep e f
  have loc (x) : (F x ∈ K ↔ x ∈ K) ∧ (F x ∈ D.upper '' D.knot ↔ x ∈ D.upper '' D.knot) := by
    by_cases a : x ∈ ⋃ i, W i
    · obtain ⟨i,b⟩ := mem_iUnion.mp a
      rw [eq i b]
      have t := (Paint.stays (f i) x).mpr b
      refine ⟨?_,ink i x b⟩
      rcases part i with yes|no
      · exact iff_of_true (yes t) (yes b)
      exact iff_of_false (disjoint_left.mp no t) (disjoint_left.mp no b)
    rw [out a]; exact ⟨Iff.rfl,Iff.rfl⟩
  refine ⟨F,fun x a => out (by
    intro b; obtain ⟨i,v⟩ := mem_iUnion.mp b; exact a (sub i v)),?_,fun x => (loc x).2,?_⟩
  · ext y; obtain ⟨x,rfl⟩ := F.surjective y
    rw [F.injective.mem_set_image,(loc x).1]
  intro c a
  let i : I := ⟨c,a⟩
  rw [((eq i).mono (show g.block c 3 ⊆ W i from image_mono
    (closedBall_subset_closedBall (hs i).1.le))).image_eq]
  exact fit i

#print axioms Buffered.contract

end Diao.Diagram.Guard
end
