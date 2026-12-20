module

public import Diao.Apron

/-!
Close an end by a disk times a signed interval. Use polar coordinates
on the disk, with radius from 0 to 4. Up to radius 1 the layers are flat
squares. From 1 to 2 they turn along nested square sides. From 2 to 3
the rim grows its teeth. The last unit is a product.
-/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao.Bowl

open Rack Stamp

abbrev Radius := Icc (0:ℝ) 4
def rim : Radius := ⟨4,by norm_num⟩
abbrev Sector (n : ℕ) := Label n × Radius
abbrev Block (n : ℕ) := Sector n × Depth

variable {n : ℕ} {x y : Label n} {s t : ℝ} {u v : Depth}

def axis (t : ℝ) (u : Depth) := min 0 (max t 1 - 2)*(2+u) + max 2 t - 4
def shade (t : ℝ) := min 1 (max 0 (t-2))
def cross (x : Label n) (t : ℝ) (u : Depth) :=
  brush (dim n) (shade t) ((min t 1) • bare (x,u))
def draw (x : Label n) (t : ℝ) (u : Depth) : Space :=
  !₂[axis t u,(cross x t u).1,(cross x t u).2]
def mold (b : Block n) := draw b.1.1 b.1.2 b.2

theorem continuous_mold : Continuous (mold (n := n)) := by
  have c : Continuous fun b : Block n => cross b.1.1 b.1.2 b.2 := by
    refine (continuous_brush _).comp (Continuous.prodMk ?_ ?_)
    · fun_prop
    exact (continuous_fst.snd.subtypeVal.min continuous_const).smul
      (continuous_bare.comp (continuous_fst.fst.prodMk continuous_snd))
  unfold mold draw
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous fun b : Block n => axis b.1.2 b.2
    unfold axis; fun_prop
  exact c.fst
  exact c.snd

lemma axis_inner (ht : t ≤ 1) (u) : axis t u = -4-u := by
  rw [axis,max_eq_right ht,min_eq_right (by norm_num),max_eq_left (by linarith)]; ring

lemma axis_back (ht : t ≤ 2) (u) : axis t u = (max t 1 - 2)*(2+u) - 2 := by
  rw [axis,min_eq_right (sub_nonpos.mpr (max_le ht (by norm_num))),max_eq_left ht]; ring

lemma axis_front (ht : 2 ≤ t) (u) : axis t u = t-4 := by
  rw [axis,min_eq_left (sub_nonneg.mpr (ht.trans (le_max_left _ _))),max_eq_right ht,zero_mul,zero_add]

lemma low (ht : t < 2) (u) : axis t u < -2 := by
  rw [axis_back ht.le]
  linarith only [mul_neg_of_neg_of_pos (sub_neg.mpr (max_lt ht (by norm_num : (1:ℝ) < 2)))
    (show 0 < 2+(u:ℝ) by linarith [u.property.1])]

lemma front_only (h : -1 < axis t u) : 3 < t := by
  rcases lt_or_ge t 2 with ht|ht
  · linarith [low ht u]
  rw [axis_front ht] at h; linarith

lemma cross_back (ht : t ≤ 2) (x : Label n) (u) : cross x t u = (min t 1) • bare (x,u) := by
  rw [cross,shade,max_eq_left (sub_nonpos.mpr ht),min_eq_right zero_le_one,brush_zero]

lemma cross_front (ht : 2 ≤ t) (x : Label n) (u) :
    cross x t u = brush (dim n) (shade t) (bare (x,u)) := by
  rw [cross,min_eq_right (by linarith : 1 ≤ t),one_smul]

lemma collar (ht : 3 ≤ t) (x : Label n) (u) :
    draw x t u = !₂[t-4,((plain n).patch.map (x,u)).1,((plain n).patch.map (x,u)).2] := by
  have h : 2 ≤ t := by linarith
  rw [draw,axis_front h,cross_front h,shade,max_eq_right (sub_nonneg.mpr h),
    min_eq_left (by linarith : 1 ≤ t-2),(bare_info x u).2]

private lemma back_radius (ht : t ∈ Icc (0:ℝ) 2) (x : Label n) (u) :
    ‖cross x t u‖ = min t 1 * (width n + u) := by
  rw [cross_back ht.2,norm_smul_of_nonneg (le_min ht.1 zero_le_one),(bare_info x u).1]

private lemma time_le (hs : 0 ≤ s) (ht : 0 ≤ t)
    (a : axis t u = axis s v) (b : cross x t u = cross y s v) : s ≤ t := by
  by_contra! before
  rcases lt_or_ge t 2 with lt|ge
  swap
  · rw [axis_front ge,axis_front (ge.trans before.le)] at a; linarith
  have h : s < 2 := by
    by_contra! ge
    rw [axis_front ge] at a; linarith [low lt u]
  have k := congrArg norm b
  rw [back_radius ⟨ht,lt.le⟩,back_radius ⟨hs,h.le⟩] at k
  have pos : 0 < width n + u := by linarith [large n,u.property.1]
  rcases le_or_gt s 1 with early|late
  · rw [axis_inner (before.le.trans early),axis_inner early] at a
    rw [min_eq_left (before.le.trans early),min_eq_left early,
      show (v:ℝ) = u by linarith] at k
    exact before.ne (mul_right_cancel₀ pos.ne' k)
  have le : (v:ℝ) ≤ u := by
    rw [min_eq_right late.le] at k
    linarith only [k,mul_le_mul_of_nonneg_right (min_le_right t 1) pos.le]
  rw [axis_back lt.le,axis_back h.le,max_eq_left late.le] at a
  have more : max t 1 < s := max_lt before late
  linarith only [a,mul_lt_mul_of_pos_right more (show 0 < 2+(u:ℝ) by linarith [u.property.1]),
    mul_le_mul_of_nonpos_left le (sub_nonpos.mpr h.le)]

theorem identify (ht : 0 ≤ t) (hs : 0 ≤ s) : draw x t u = draw y s v ↔
    t = s ∧ u = v ∧ (t = 0 ∨ x = y) := by
  constructor
  · intro e
    have a : axis t u = axis s v := congrArg (· 0) e
    have b : cross x t u = cross y s v := Prod.ext (congrArg (· 1) e) (congrArg (· 2) e)
    obtain rfl := le_antisymm (time_le ht hs a.symm b.symm) (time_le hs ht a b)
    refine ⟨rfl,?_⟩
    rcases ht.eq_or_lt with eq|pos
    · subst t
      rw [axis_inner zero_le_one,axis_inner zero_le_one] at a
      exact ⟨Subtype.ext (by linarith),.inl rfl⟩
    have h : bare (x,u) = bare (y,v) := by
      rcases le_total t 2 with le|ge
      · rw [cross_back le,cross_back le] at b
        exact smul_right_injective Point (lt_min pos zero_lt_one).ne' b
      rw [cross_front ge,cross_front ge] at b
      exact brush_inj _ (le_min zero_le_one (le_max_left _ _)) b
    exact ⟨(Prod.mk.inj (bare_inj h)).2,.inr (Prod.mk.inj (bare_inj h)).1⟩
  rintro ⟨rfl,rfl,rfl|rfl⟩
  · simp [draw,cross]
  rfl

theorem bounded (n : ℕ) : ∃ b ≥ (1:ℝ), ∀ z : Block n,
    (mold z) 0 ∈ Icc (-b) 0 ∧ |mold z 1| ≤ b ∧ |mold z 2| ≤ b := by
  let _ : Fact (0 < Belt.period n) := ⟨Belt.pos _⟩
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_mold (n := n)).continuousOn
  refine ⟨max 1 b,le_max_left _ _,fun z => ?_⟩
  have le (i) : |mold z i| ≤ max 1 b :=
    (PiLp.norm_apply_le (mold z) i).trans ((hb z trivial).trans (le_max_right _ _))
  refine ⟨⟨(abs_le.mp (le 0)).1,?_⟩,le 1,le 2⟩
  change axis z.1.2 z.2 ≤ 0
  rcases lt_or_ge (z.1.2:ℝ) 2 with h|h
  · linarith [low h z.2]
  rw [axis_front h]; exact sub_nonpos.mpr z.1.2.property.2

#print axioms continuous_mold
#print axioms identify
#print axioms bounded

end Diao.Bowl
end
