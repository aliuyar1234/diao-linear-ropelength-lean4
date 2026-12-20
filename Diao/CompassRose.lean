module

public import Diao.OrderArc

/-! A set of singleton fibres determines a circle homeomorphism
on its marks. For at most three marks any matching is possible. -/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao.Paint.Circular
open Plot (Phase)

theorem extend {A : Set Phase} (fin : A.Finite) {g : Phase → Phase} (c : Continuous g) (i : InjOn g A)
    (unique : 3 < A.ncard → ∀ x ∈ A, ∀ y, g x = g y → x = y) :
    ∃ e : Phase ≃ₜ Phase, EqOn e g A := by
  rcases A.eq_empty_or_nonempty with rfl|⟨w,hw⟩
  · exact ⟨Homeomorph.refl _,fun _ h => h.elim⟩
  let t (x : ℝ) := (x : Phase) + w
  let f (x) := coord (g (t x) - g w)
  let S := J ∩ t ⁻¹' A
  have it : InjOn t J := fun _ a _ b e => inj (Ioo_subset_Ico_self a) (Ioo_subset_Ico_self b)
    (add_right_cancel e)
  have off (x) (m : x ∈ J) : t x ≠ w := fun e => nonzero m (add_right_cancel (e.trans (zero_add w).symm))
  have maps : MapsTo t S (A \ {w}) := fun x m => ⟨m.2,off x m.1⟩
  have size := ncard_le_ncard_of_injOn t (s := S) (t := A \ {w}) (fun _ h => maps h)
    (it.mono inter_subset_left) fin.sdiff
  rw [ncard_sdiff_singleton_of_mem hw] at size
  have value (x) : (f x : Phase) = g (t x) - g w := (rep _).2
  have same (x y) (h : f x = f y) : g (t x) = g (t y) :=
    sub_left_inj.mp ((value x).symm.trans (by rw [h,value]))
  obtain ⟨u,zero,hit⟩ := fit (S := S) (fin.sdiff.of_injOn maps (it.mono inter_subset_left))
    inter_subset_left (f := f) (fun x m => mid (sub_ne_zero.mpr (fun e => off x m.1 (i m.2 hw e))))
    (fun x hx y hy h => it hx.1 hy.1 (i hx.2 hy.2 (same x y h))) (by
      intro l
      have solo := unique (by omega)
      refine ⟨fun x hx => ?_,fun x hx y hy h => it hx.1 hy (solo _ hx.2 _ (same x y h))⟩
      have n : g (t x) - g w ≠ 0 := sub_ne_zero.mpr fun e => off x hx (solo w hw _ e.symm).symm
      exact ((unwrap n).comp (f := fun r => g (t r) - g w) (by unfold t; fun_prop)).continuousWithinAt)
  refine ⟨((Homeomorph.subRight w).trans u).trans (Homeomorph.addRight (g w)),fun z hz => ?_⟩
  change u (z-w) + g w = g z
  by_cases d : z = w
  · simp [d,zero]
  let x := coord (z-w)
  have k : (x : Phase) = z-w := (rep _).2
  have e : t x = z := by unfold t; rw [k,sub_add_cancel]
  rw [← k,hit x ⟨mid (sub_ne_zero.mpr d),show t x ∈ A by rwa [e]⟩,value,e,sub_add_cancel]

theorem section_fit {Z : Set Phase} (fin : Z.Finite) {g : Phase → Phase} (c : Continuous g)
    (a : Z → Phase) (right : ∀ z, g (a z) = z) (unique : 3 < Z.ncard → ∀ z ∈ Z, ∀ x y,
      g x = z → g y = z → x = y) : ∃ h : Phase ≃ₜ Phase, ∀ z : Z, h z = a z := by
  have ia : Injective a := fun x y e => Subtype.ext ((right x).symm.trans (by rw [e,right]))
  have i : InjOn g (range a) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    rw [right,right] at e; exact congrArg a (Subtype.ext e)
  let _ := fin.to_subtype
  obtain ⟨e,h⟩ := extend (finite_range a) c i (by
    rw [ncard_range_of_injective ia,Nat.card_coe_set_eq]
    rintro l _ ⟨z,rfl⟩ y k
    exact unique l _ z.property _ _ (right z) (k.symm.trans (right z)))
  exact ⟨e.symm,fun z => e.symm_apply_eq.mpr ((h (mem_range_self _)).trans (right z)).symm⟩

#print axioms section_fit

end Diao.Paint.Circular
end
