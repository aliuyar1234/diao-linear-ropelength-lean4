module

public import Diao.Folds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Simultaneous motion of all marks on the perimeter cylinder during the
change of row breaks. The abscissas are real lifts in a common label
order. The spatial estimate holds against *every* translate by a period,
so does not require a seam disjoint from the moving marks.
-/

public section
open Set
noncomputable section
namespace Diao

variable {n : ℕ} {S : ℝ} {p q : Fin n → ℝ × ℝ}

/-- Circumference `8*S` and chart height `S/8`. Both orientations of the
gap are tested. Its positivity in both directions bounds the span. -/
structure Rim (S d : ℝ) (p : Fin n → ℝ × ℝ) : Prop where
  bounds : ∀ i, (p i).1 ∈ Icc 0 (16*S) ∧ (p i).2 ∈ Icc 0 (S/8)
  gaps : ∀ i j, i < j →
    OrderedGap d ((p j).1 - (p i).1) ((p j).2 - (p i).2) ∧
    OrderedGap d (8*S - ((p j).1 - (p i).1)) ((p i).2 - (p j).2)

private def stage (s : ℝ) := min (max s 0) 1
private def across (s : ℝ) := (stage s + stage (s-2)) / 2
private def blend (t x y : ℝ) := (1-t)*x + t*y

private lemma stage_unit (s : ℝ) : stage s ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private lemma stage_lip (s t : ℝ) : |stage s - stage t| ≤ |s-t| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (s-t))] using
      abs_max_sub_max_le_max s 0 t 0
  simp

private lemma across_lip (s t : ℝ) : |across s - across t| ≤ |s-t| := by
  have h := stage_lip (s-2) (t-2)
  rw [sub_sub_sub_cancel_right] at h
  unfold across
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp (stage_lip s t)).1, (abs_le.mp (stage_lip s t)).2,
    (abs_le.mp h).1, (abs_le.mp h).2]

private lemma blend_mem {B x y t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc 0 B) (hy : y ∈ Icc 0 B) : blend t x y ∈ Icc 0 B := by
  have h := sub_nonneg.mpr ht.2
  unfold blend
  exact ⟨add_nonneg (mul_nonneg h hx.1) (mul_nonneg ht.1 hy.1),
    (add_le_add (mul_le_mul_of_nonneg_left hx.2 h)
      (mul_le_mul_of_nonneg_left hy.2 ht.1)).trans_eq (by ring)⟩

private lemma blend_lip {s t u v x y B : ℝ} (hx : x ∈ Icc 0 B) (hy : y ∈ Icc 0 B)
    (hb : B ≤ 16*S) (hs : 0 < S) (hu : |u-v| ≤ |s/S-t/S|) :
    |blend u x y - blend v x y| ≤ 16*|s-t| := by
  have h : |y-x| ≤ 16*S := (abs_le.mpr (show -B ≤ y-x ∧ y-x ≤ B by
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])).trans hb
  rw [show blend u x y - blend v x y = (u-v)*(y-x) by unfold blend; ring, abs_mul]
  refine (mul_le_mul hu h (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
  rw [← sub_div, abs_div, abs_of_pos hs, mul_left_comm, div_mul_cancel₀ _ hs.ne']

private lemma phase_gap {g₀ g₁ y₀ y₁ : ℝ} (h₀ : OrderedGap 8 g₀ y₀)
    (h₁ : OrderedGap 8 g₁ y₁) (t : ℝ) :
    OrderedGap 4 (blend (across t) g₀ g₁) (blend (stage (t-1)) y₀ y₁) := by
  have phase (x) := midpoint_switch h₀ h₁ (stage_unit x).1 (stage_unit x).2
  have lo (x : ℝ) (hx : x ≤ 0) : stage x = 0 := by
    rw [stage, max_eq_right hx, min_eq_left zero_le_one]
  have hi (x : ℝ) (hx : 1 ≤ x) : stage x = 1 := min_eq_right (hx.trans (le_max_left _ _))
  unfold blend across
  rcases le_total t 1 with ht | ht
  · rw [lo (t-2) (by linarith), lo (t-1) (by linarith)]
    convert (phase t).1 using 1 <;> ring
  rw [hi t ht]
  rcases le_total t 2 with hu | hu
  · rw [lo (t-2) (by linarith)]
    convert (phase (t-1)).2.1 using 1
    ring
  rw [hi (t-1) (by linarith)]
  convert (phase (t-2)).2.2 using 1 <;> ring

lemma Rim.separated (h : Rim S 4 p) (hs : 0 < S) (i j : Fin n) (hne : i ≠ j) (m : ℤ) :
    4 ≤ dist ((p i).1 + (m:ℝ)*(8*S), (p i).2) (p j) := by
  have forward (a b : Fin n) (hab : a < b) (k : ℤ) :
      4 ≤ max |(p b).1 + (k:ℝ)*(8*S) - (p a).1| |(p b).2 - (p a).2| := by
    obtain ⟨h₁,h₂⟩ := h.gaps a b hab
    by_contra! close
    obtain ⟨dx, dy⟩ := max_lt_iff.mp close
    rcases le_or_gt 0 k with hk | hk
    · have hpos := mul_nonneg (show (0:ℝ) ≤ k by exact_mod_cast hk) (show 0 ≤ 8*S by positivity)
      exact (abs_lt.mp dy).2.not_ge (h₁.2 (by linarith only [hpos,(abs_lt.mp dx).2]))
    have hk' : (k:ℝ)+1 ≤ 0 := by exact_mod_cast Int.add_one_le_of_lt hk
    have hneg := mul_nonpos_of_nonpos_of_nonneg hk' (show 0 ≤ 8*S by positivity)
    have hv := h₂.2 (by linarith only [hneg,(abs_lt.mp dx).1])
    linarith only [hv,(abs_lt.mp dy).1]
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases lt_or_gt_of_ne hne with hij | hji
  · have g := forward i j hij (-m)
    rw [Int.cast_neg, show (p j).1 + -(m:ℝ)*(8*S) - (p i).1 =
      -((p i).1 + (m:ℝ)*(8*S) - (p j).1) by ring, abs_neg, abs_sub_comm (p j).2] at g
    exact g
  exact forward j i hji m

/-- All the rising rows can move at once in axial length `3*S`.
The conclusion controls cyclic order, the height range, transverse speed
and distances on the cylinder × axis, even between different levels. -/
theorem cyclic_motion (hs : 0 < S) (hp : Rim S 8 p) (hq : Rim S 8 q) :
    ∃ r : ℝ → Fin n → ℝ × ℝ, r 0 = p ∧ r (3*S) = q ∧ (∀ t, Rim S 4 (r t)) ∧
      (∀ s t i, dist (r s i) (r t i) ≤ 16*|s-t|) ∧
      ∀ s t i j, i ≠ j → ∀ m : ℤ,
        4/17 ≤ max (dist ((r s i).1 + (m:ℝ)*(8*S), (r s i).2) (r t j)) |s-t| := by
  let r (z : ℝ) (i : Fin n) :=
    (blend (across (z/S)) (p i).1 (q i).1, blend (stage (z/S-1)) (p i).2 (q i).2)
  have rim (z) : Rim S 4 (r z) := by
    constructor
    · intro i
      have hu : across (z/S) ∈ Icc (0:ℝ) 1 := by
        unfold across
        constructor <;> linarith [(stage_unit (z/S)).1,(stage_unit (z/S)).2,
          (stage_unit (z/S-2)).1,(stage_unit (z/S-2)).2]
      exact ⟨blend_mem hu (hp.bounds i).1 (hq.bounds i).1,
        blend_mem (stage_unit _) (hp.bounds i).2 (hq.bounds i).2⟩
    intro i j h
    obtain ⟨pa,pb⟩ := hp.gaps i j h
    obtain ⟨qa,qb⟩ := hq.gaps i j h
    dsimp only [r]
    constructor
    · convert phase_gap pa qa (z/S) using 1 <;> unfold blend <;> ring
    convert phase_gap pb qb (z/S) using 1 <;> unfold blend <;> ring
  have lip (s t i) : dist (r s i) (r t i) ≤ 16*|s-t| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (blend_lip (hp.bounds i).1 (hq.bounds i).1 le_rfl hs (across_lip _ _))
      (blend_lip (hp.bounds i).2 (hq.bounds i).2 (by linarith) hs ?_)
    simpa only [sub_sub_sub_cancel_right] using stage_lip (s/S-1) (t/S-1)
  refine ⟨r,?_,?_,rim,lip,?_⟩
  · funext i; norm_num [r, blend, across, stage, min_def, max_def]
  · funext i; norm_num [r, mul_div_cancel_right₀ _ hs.ne', blend, across, stage, min_def, max_def]
  intro s t i j hij m
  have speed := lip t s j
  rw [abs_sub_comm t s] at speed
  have h := spatial_gap (p := fun z => ((r z i).1 + (m:ℝ)*(8*S), (r z i).2))
    (q := fun z => r z j) (s := s) (t := t) (by norm_num : (0:ℝ) ≤ 16)
    ((rim s).separated hs i j hij m) speed
  rwa [show (1:ℝ)+16 = 17 by norm_num] at h

#print axioms cyclic_motion

end Diao
end
