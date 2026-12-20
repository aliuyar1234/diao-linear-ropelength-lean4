module

public import Diao.Diagram

/-!
Comparison with Diao's formulation, Oberwolfach Report 22/2013, p. 1327,
§§5–6. If no uniform bound exists, one can choose a sequence for which
the ratio actually tends to infinity, not merely an unbounded sequence.
-/

@[expose] public section

open Set Filter

noncomputable section
namespace Diao

def LinearBound : Prop :=
  ∃ C > (0:ℝ), ∀ K : Set Space, Tame K → Knotted K → Rop K ≤ C * cr K

def Superlinear : Prop :=
  ∃ K : ℕ → Set Space, (∀ n, Tame (K n) ∧ Knotted (K n)) ∧
    Tendsto (fun n => Rop (K n) / cr (K n)) atTop atTop

theorem question_iff : LinearBound ↔ ¬ Superlinear := by
  constructor
  · rintro ⟨C,_,bound⟩ ⟨K,ok,grow⟩
    obtain ⟨n,hn⟩ := (grow.eventually (eventually_gt_atTop C)).exists
    obtain ⟨ht,hk⟩ := ok n
    exact hn.not_ge ((div_le_iff₀ (by exact_mod_cast cr_pos ht hk : (0:ℝ) < cr (K n))).mpr
      (bound _ ht hk))
  intro no
  by_contra fail
  unfold LinearBound at fail
  push Not at fail
  have pick (n : ℕ) : ∃ K, Tame K ∧ Knotted K ∧ (n:ℝ) < Rop K / cr K := by
    obtain ⟨K,ht,hk,large⟩ := fail ((n:ℝ)+1) (by positivity)
    have pos : (0:ℝ) < cr K := by exact_mod_cast cr_pos ht hk
    exact ⟨K,ht,hk,(lt_div_iff₀ pos).mpr (by linarith)⟩
  choose K ht hk lt using pick
  exact no ⟨K,fun n => ⟨ht n,hk n⟩,tendsto_atTop_mono (fun n => (lt n).le) tendsto_natCast_atTop_atTop⟩

#print axioms question_iff

end Diao
end
