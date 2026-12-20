module

public import Diao.Recess

/-!
Use one scalar to recover which part of an added collar a point came
from. The same argument works for a long sleeve and for many boundary
circles in distinct coordinate planes.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao.Recess

variable {X : Type} [TopologicalSpace X] {F K : Set X}

def layers (f : X → unitInterval → X) (r : X → ℝ)
    (c : Continuous (uncurry f)) (inj : ∀ t, Injective fun x => f x t)
    (last : ∀ x, f x 1 = x) (marks : ∀ x t, f x t ∈ K ↔ x ∈ K)
    (bound : ∀ x t, r (f x t) ≤ t) (rim : ∀ x t, r (f x t) = (t:ℝ) ↔ x ∈ F)
    (onto : ∀ t : unitInterval, ∀ z, r z ≤ t → ∃ x, f x t = z) : Recess F K where
  slide := f
  cont := c
  last := last
  ink := marks
  unique := by
    have clock (x t) (h : x ∈ F ∨ t = 0) : max 0 (r (f x t)) = (t:ℝ) := by
      rcases h with h|rfl
      · rw [(rim x t).mpr h,max_eq_right t.property.1]
      exact max_eq_left (bound x 0)
    intro x y t u hx hy e
    obtain rfl : t = u := Subtype.ext ((clock _ _ hx).symm.trans
      ((congrArg (fun p => max 0 (r p)) e).trans (clock _ _ hy)))
    exact ⟨inj t e,rfl⟩
  full := by
    intro z
    have h := bound z 1
    rw [last] at h
    let t : unitInterval := ⟨max 0 (r z),le_max_left _ _,max_le zero_le_one h⟩
    obtain ⟨x,eq⟩ := onto t z (le_max_right _ _)
    refine ⟨x,t,?_,eq⟩
    rcases le_total 0 (r z) with h|h
    · exact .inl ((rim _ _).mp ((congrArg r eq).trans (max_eq_right h).symm))
    exact .inr (Subtype.ext (max_eq_left h))

def drawIn (s t : unitInterval) : unitInterval :=
  ⟨((2+2*(t:ℝ))*s+1-t)/4,by
    have a := mul_nonneg (by linarith [t.property.1] : 0 ≤ 2+2*(t:ℝ)) s.property.1
    have b := mul_le_of_le_one_right (by linarith [t.property.1] : 0 ≤ 2+2*(t:ℝ)) s.property.2
    constructor <;> linarith [t.property.2]⟩

def sleeve (A : Set X) : Recess {p : X × unitInterval | p.2 = 0 ∨ p.2 = 1} {p | p.1 ∈ A} := by
  refine layers (fun p t => (p.1, drawIn p.2 t))
    (fun p => max (1-4*(p.2:ℝ)) (4*(p.2:ℝ)-3)) ?_ ?_ ?_ (fun _ _ => Iff.rfl) ?_ ?_ ?_
  · exact continuous_fst.fst.prodMk (((((continuous_const.add
      (continuous_const.mul continuous_snd.subtypeVal)).mul continuous_fst.snd.subtypeVal).add
        continuous_const).sub continuous_snd.subtypeVal).div_const _ |>.subtype_mk _)
  · rintro t ⟨x,s⟩ ⟨y,u⟩ e
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    have a := congrArg Subtype.val h
    simp only [drawIn] at a
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀
      (by linarith [t.property.1] : 2+2*(t:ℝ) ≠ 0) (by linarith)))
  · rintro ⟨x,s⟩; exact Prod.ext rfl (Subtype.ext (by norm_num [drawIn]))
  · rintro ⟨x,s⟩ t
    have pos : 0 ≤ 2+2*(t:ℝ) := by linarith [t.property.1]
    simp only [drawIn,max_le_iff]
    constructor <;> linarith [mul_nonneg pos s.property.1,mul_le_of_le_one_right pos s.property.2]
  · rintro ⟨x,s⟩ t
    have pos : 0 < 2+2*(t:ℝ) := by linarith [t.property.1]
    simp only [drawIn,mem_ofPred_eq]
    constructor
    · intro e
      rcases max_choice (1-4*(((2+2*(t:ℝ))*s+1-t)/4)) (4*(((2+2*(t:ℝ))*s+1-t)/4)-3) with a|a
      · exact .inl (Subtype.ext (mul_left_cancel₀ pos.ne' (by change _ = _ * (0:ℝ); linarith)))
      exact .inr (Subtype.ext (mul_left_cancel₀ pos.ne' (by change _ = _ * (1:ℝ); linarith)))
    rintro (rfl|rfl) <;> norm_num
    · rw [max_eq_left (by linarith)]; ring
    rw [max_eq_right (by linarith)]; ring
  rintro t ⟨x,s⟩ le
  obtain ⟨a,b⟩ := max_le_iff.mp le
  have pos : 0 < 2+2*(t:ℝ) := by linarith [t.property.1]
  let u : unitInterval := ⟨(4*(s:ℝ)-1+t)/(2+2*(t:ℝ)),div_nonneg (by linarith) pos.le,
    (div_le_one pos).mpr (by linarith)⟩
  refine ⟨(x,u),Prod.ext rfl (Subtype.ext ?_)⟩
  simp only [drawIn,u,mul_div_cancel₀ _ pos.ne']; ring

#print axioms sleeve

end Diao.Recess
end
