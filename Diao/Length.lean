module

public import Diao.Tube
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Linear length from a cubic box and lower chords. It suffices to sample
the first half of a period. This avoids any tube-volume regularity issue.
-/

@[expose] public section

open Set Real

noncomputable section
namespace Diao

abbrev Space := EuclideanSpace ℝ (Fin 3)

private lemma one_cell {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c)
    (he : ⌊x/c⌋₊ = ⌊y/c⌋₊) : |x-y| ≤ c := by
  have h₁ := Nat.floor_le (div_nonneg hx hc.le)
  have h₂ := Nat.lt_floor_add_one (x/c)
  rw [he] at h₁ h₂
  rw [le_div_iff₀ hc] at h₁
  rw [div_lt_iff₀ hc] at h₂
  have h₃ := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hy hc.le))
  have h₄ := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (y/c))
  apply abs_le.mpr
  constructor <;> linarith

private lemma cell_chord {x y : Space} {c : ℝ} (hc : 0 < c)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (he : ∀ i, ⌊x i / c⌋₊ = ⌊y i / c⌋₊) : ‖x-y‖ < 4*c := by
  rw [← dist_eq_norm, EuclideanSpace.dist_eq,
    Real.sqrt_lt (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)]
  calc
    _ ≤ ∑ _ : Fin 3, c^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ dist_nonneg _ 2
      rw [Real.dist_eq]
      exact one_cell (hx i) (hy i) hc (he i)
    _ < _ := by simp; nlinarith [sq_pos_of_pos hc]

variable {γ : ℝ → Space} {L a δ B n : ℝ}

/-- Count grid cells hit by the separated samples at `k * δ/2`.
The length parameter is the original period, before averaging. -/
theorem Control.length_bound (h : Control γ L a δ) (hL : 0 < L) (ha : 0 < a)
    (hd : 0 < δ) (hB : 0 < B) (hn : 1 ≤ n)
    (hbox : ∀ s i, γ s i ∈ Icc 0 (B*n^(1/3:ℝ))) :
    L ≤ δ * (B/(a*δ/8)+1)^3 * n := by
  let c := a*δ/8
  let D := B*n^(1/3:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hD : 0 < D := by unfold D; positivity
  let N := ⌊L/δ⌋₊+1
  let M := ⌊D/c⌋₊+1
  let s (i : Fin N) := (i.val:ℝ)*(δ/2)
  have sep {i j : Fin N} (hij : i < j) : 4*c ≤ ‖γ (s j) - γ (s i)‖ := by
    have h₁ : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have h₂ : (j.val:ℝ) ≤ L/δ := by
      refine le_trans ?_ (Nat.floor_le (div_nonneg hL.le hd.le))
      exact_mod_cast Nat.le_of_lt_succ j.isLt
    rw [show 4*c = a*δ/2 by unfold c; ring]
    apply h.far
    · unfold s
      linarith only [mul_le_mul_of_nonneg_right h₁ hd.le]
    unfold s
    linarith only [(le_div_iff₀ hd).mp h₂, mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hd.le]
  let cell (i : Fin N) (k : Fin 3) : Fin M :=
    ⟨⌊γ (s i) k / c⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (hbox _ _).2 hc.le))⟩
  have distinct {i j : Fin N} (hij : i < j) (e : cell i = cell j) : False := by
    refine (not_lt_of_ge (sep hij)) (cell_chord hc (fun k => (hbox _ k).1)
      (fun k => (hbox _ k).1) ?_)
    intro k
    exact congrArg Fin.val (congrFun e.symm k)
  have inj : Function.Injective cell := by
    intro i j e
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (distinct lt e).elim
    · exact eq
    exact (distinct gt e.symm).elim
  have hNM : N ≤ M^3 := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective cell inj
  have hN : L/δ ≤ (N:ℝ) := by simpa [N] using (Nat.lt_floor_add_one (L/δ)).le
  have hM : (M:ℝ) ≤ (B/c+1)*n^(1/3:ℝ) := by
    unfold M
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, div_mul_eq_mul_div]
    exact add_le_add (Nat.floor_le (div_nonneg hD.le hc.le))
      (one_le_rpow hn (by norm_num))
  have hcube : (n^(1/3:ℝ))^3 = n := by
    rw [← rpow_mul_natCast (by linarith : 0 ≤ n), show (1/3:ℝ)*(↑(3:ℕ)) = 1 by norm_num,
      rpow_one]
  have hlength := hN.trans ((show (N:ℝ) ≤ (M:ℝ)^3 by exact_mod_cast hNM).trans
    (pow_le_pow_left₀ (by positivity) hM 3))
  rw [mul_pow, hcube, div_le_iff₀ hd] at hlength
  exact hlength.trans_eq (by unfold c; ring)

#print axioms Control.length_bound

end Diao
end
