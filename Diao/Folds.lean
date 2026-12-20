module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Uniform separation for moving marks. All across-level and miter estimates use
the max metric, which is bounded by the Euclidean metric in these coordinates.
-/

@[expose] public section

noncomputable section
namespace Diao

-- Progress spent on the three successive legs of the hairpin.
def up (H t : ℝ) := min t H
def bridge (H t : ℝ) := min (max (t-H) 0) 4
def down (H t : ℝ) := max (t-H-4) 0

def hairpin (H t : ℝ) : ℝ × ℝ :=
  ((up H t + down H t) / H + bridge H t, up H t - down H t)

private lemma total_progress (H t : ℝ) : up H t + bridge H t + down H t = t := by
  unfold up bridge down
  rcases le_total t H with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : t-H ≤ 0), min_eq_left (by norm_num),
        max_eq_right (by linarith : t-H-4 ≤ 0)]
    ring
  rw [min_eq_right h, max_eq_left (by linarith : 0 ≤ t-H)]
  rcases le_total (t-H) 4 with g | g
  · rw [min_eq_left g, max_eq_right (by linarith : t-H-4 ≤ 0)]
    ring
  rw [min_eq_right g, max_eq_left (by linarith : 0 ≤ t-H-4)]
  ring

/-- Sliding through parameter distance H+4, then translating by -5, reverses
the heights while keeping the same abscissas. -/
theorem hairpin_ends {H p : ℝ} (hH : 1 ≤ H) (h : 0 ≤ p) (hp : p ≤ H) :
    hairpin H p = (p/H,p) ∧ hairpin H (p+(H+4)) = (5+p/H,H-p) := by
  have hpos : 0 < H := by linarith
  unfold hairpin up down bridge
  rw [min_eq_left hp, max_eq_right (by linarith : p-H-4 ≤ 0),
      max_eq_right (by linarith : p-H ≤ 0), min_eq_left (by norm_num),
      min_eq_right (by linarith : H ≤ p+(H+4)),
      max_eq_left (by linarith : 0 ≤ p+(H+4)-H-4),
      max_eq_left (by linarith : 0 ≤ p+(H+4)-H),
      min_eq_right (by linarith : 4 ≤ p+(H+4)-H)]
  simp only [add_zero, sub_zero, Prod.mk.injEq, true_and]
  rw [show p+(H+4)-H-4 = p by ring, add_div, div_self hpos.ne']
  constructor <;> ring

/-- Strict order, unit max-speed and a lower separation of 2 for every pair
at progress gap at least 4. This includes different legs during a slide. -/
theorem hairpin_control {H p q : ℝ} (hH : 1 ≤ H) (hlt : p < q) :
    let dx := (hairpin H q).1 - (hairpin H p).1
    let dy := (hairpin H q).2 - (hairpin H p).2
    0 < dx ∧ max dx |dy| ≤ q-p ∧ (4 ≤ q-p → 2 ≤ max dx |dy|) := by
  let a := up H q - up H p
  let b := bridge H q - bridge H p
  let c := down H q - down H p
  have ha : 0 ≤ a := sub_nonneg.mpr (min_le_min_right H hlt.le)
  have hb : 0 ≤ b := sub_nonneg.mpr
    (min_le_min_right _ (max_le_max (sub_le_sub hlt.le le_rfl) le_rfl))
  have hc : 0 ≤ c := sub_nonneg.mpr
    (max_le_max (sub_le_sub (sub_le_sub hlt.le le_rfl) le_rfl) le_rfl)
  have hsum : a + b + c = q-p := by
    unfold a b c
    linarith only [total_progress H p, total_progress H q]
  have hfull : a = 0 ∨ c = 0 ∨ b = 4 := by
    rcases le_total H p with h | h
    · left
      unfold a up
      rw [min_eq_right h, min_eq_right (h.trans hlt.le), sub_self]
    rcases le_total (q-H) 4 with k | k
    · right; left
      unfold c down
      rw [max_eq_right (by linarith : q-H-4 ≤ 0), max_eq_right (by linarith : p-H-4 ≤ 0), sub_self]
    right; right
    unfold b bridge
    rw [max_eq_left (by linarith : 0 ≤ q-H), min_eq_right k, max_eq_right (by linarith : p-H ≤ 0),
        min_eq_left (by norm_num : (0:ℝ) ≤ 4), sub_zero]
  have hpos : 0 < H := by linarith
  have hdx : (hairpin H q).1 - (hairpin H p).1 = (a+c)/H+b := by
    simp only [hairpin, a, b, c]
    ring
  have hdy : (hairpin H q).2 - (hairpin H p).2 = a-c := by
    simp only [hairpin, a, c]
    ring
  have hlo : 0 ≤ (a+c)/H := by positivity
  have hhi := div_le_self (show 0 ≤ a+c by positivity) hH
  dsimp only
  rw [hdx, hdy]
  refine ⟨?_, max_le (by linarith only [hhi, hsum]) (abs_le.mpr ⟨by linarith, by linarith⟩), ?_⟩
  · rcases hb.eq_or_lt with h | h
    · exact add_pos_of_pos_of_nonneg (div_pos (by linarith) hpos) hb
    exact add_pos_of_nonneg_of_pos hlo h
  intro gap
  by_contra! h
  obtain ⟨hx, hy⟩ := max_lt_iff.mp h
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hy
  rcases hfull with h | h | h <;> linarith

-- g is the forward circular gap, y the signed height difference. A
-- positive threshold denotes the required forward order for small gaps.
def OrderedGap (threshold g y : ℝ) : Prop := 0 < g ∧ (g < threshold → 4 ≤ y)

private lemma half_step {x y v s : ℝ} (hx : OrderedGap 8 x v) (hy : 0 < y)
    (hs : 0 ≤ s) (ht : s ≤ 1) : OrderedGap 4 ((1-s)*x + s*((x+y)/2)) v := by
  have h : x/2 ≤ (1-s)*x + s*((x+y)/2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht) hx.1.le, mul_nonneg hs hy.le]
  exact ⟨by linarith [hx.1], fun hg => hx.2 (by linarith)⟩

/-- Apply in both directions to every pair of marks, including the wrap
gap. The three conclusions give strict cyclic order and separation for
all times in the abscissa, height, and last abscissa moves, respectively. -/
theorem midpoint_switch {g₀ g₁ y₀ y₁ s : ℝ} (h₀ : OrderedGap 8 g₀ y₀)
    (h₁ : OrderedGap 8 g₁ y₁) (hs : 0 ≤ s) (ht : s ≤ 1) :
    let g := (g₀+g₁)/2
    OrderedGap 4 ((1-s)*g₀ + s*g) y₀ ∧
    OrderedGap 4 g ((1-s)*y₀+s*y₁) ∧
    OrderedGap 4 ((1-s)*g + s*g₁) y₁ := by
  refine ⟨half_step h₀ h₁.1 hs ht, ⟨by linarith [h₀.1, h₁.1], ?_⟩, ?_⟩
  · intro hg
    have hy₀ := h₀.2 (by linarith [h₁.1])
    have hy₁ := h₁.2 (by linarith [h₀.1])
    linarith only [mul_le_mul_of_nonneg_left hy₀ (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_left hy₁ hs]
  have h := half_step h₁ h₀.1 (sub_nonneg.mpr ht) (show 1-s ≤ 1 by linarith)
  rw [show (1-(1-s))*g₁+(1-s)*((g₁+g₀)/2) = (1-s)*((g₀+g₁)/2)+s*g₁ by ring] at h
  exact h

/-- A same-level bound and transverse speed control imply a spatial bound,
even between points taken at different levels. -/
theorem spatial_gap {X : Type*} [MetricSpace X] {p q : ℝ → X} {b U s t : ℝ}
    (hU : 0 ≤ U) (hsep : b ≤ dist (p s) (q s)) (hvel : dist (q t) (q s) ≤ U*|s-t|) :
    b/(1+U) ≤ max (dist (p s) (q t)) |s-t| := by
  refine (div_le_iff₀ (by positivity : 0 < 1+U)).mpr ?_
  have h := le_max_right (dist (p s) (q t)) |s-t|
  linarith only [hsep, hvel, dist_triangle (p s) (q t) (q s),
    le_max_left (dist (p s) (q t)) |s-t|, mul_le_mul_of_nonneg_left h hU]

def turn (u r : ℝ) : ℝ × ℝ := (u + max 0 (-r), u + max 0 r)

theorem turn_inverse (u r : ℝ) :
    min (turn u r).1 (turn u r).2 = u ∧ (turn u r).2 - (turn u r).1 = r := by
  unfold turn
  rcases le_total r 0 with h | h
  · simp only [max_eq_right (neg_nonneg.mpr h), max_eq_left h, add_zero]
    rw [min_eq_right (by linarith)]
    exact ⟨rfl, by ring⟩
  simp only [max_eq_left (neg_nonpos.mpr h), max_eq_right h, add_zero]
  rw [min_eq_left (by linarith)]
  exact ⟨rfl, by ring⟩

theorem turn_separation (u v r s : ℝ) :
    |u-v| ≤ max |(turn u r).1 - (turn v s).1| |(turn u r).2 - (turn v s).2| := by
  simpa only [(turn_inverse u r).1, (turn_inverse v s).1] using
    abs_min_sub_min_le_max (turn u r).1 (turn u r).2 (turn v s).1 (turn v s).2

#print axioms hairpin_ends
#print axioms hairpin_control
#print axioms midpoint_switch
#print axioms spatial_gap
#print axioms turn_inverse
#print axioms turn_separation

end Diao
end
