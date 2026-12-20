module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Arithmetic of the cut and the three-dimensional packing. The inputs are the
counts after the topological cut, not a formal model of a knot diagram.
-/

@[expose] public section

open Filter Real
open scoped Topology

noncomputable section

namespace Diao

private lemma from_power {x m r s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hrs : r*s = 1)
    (h : x^r ≤ m) : x ≤ m^s := by
  have := rpow_le_rpow (rpow_nonneg hx r) h hs
  rwa [← rpow_mul hx, hrs, rpow_one] at this

-- The tangent inequality at x can be used even when b > x.
private lemma charge {x b p e u r : ℝ}
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hp : b ≤ p) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hxb : x ≤ b + e) (hu : x ≤ u) :
    x^(r+1) ≤ b * p^r + (r+1)*e*u^r := by
  have hu0 := hx.trans hu
  have hp0 := hb.trans hp
  rcases hx.eq_or_lt with hz | hpos
  · rw [← hz, zero_rpow (show r + 1 ≠ 0 by positivity)]
    positivity
  have h := one_add_mul_self_le_rpow_one_add
    (s := b / x - 1) (by linarith [div_nonneg hb hpos.le]) (p := r + 1) (by linarith)
  have h' := mul_le_mul_of_nonneg_right h (rpow_nonneg hx (r+1))
  rw [show 1 + (b / x - 1) = b / x by ring,
      ← mul_rpow (div_nonneg hb hx) hx, div_mul_cancel₀ b hpos.ne'] at h'
  have ht : x^(r+1) - (r+1)*(x-b)*x^r ≤ b^(r+1) := by
    refine le_trans (le_of_eq ?_) h'
    rw [rpow_add_one hpos.ne']
    field_simp
    ring
  have hb' : b^(r+1) ≤ b * p^r := by
    rw [rpow_add_of_nonneg hb hr zero_le_one, rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hb hp hr) hb
  have hcost : (r+1)*(x-b)*x^r ≤ (r+1)*e*u^r :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (rpow_le_rpow hx hu hr) (rpow_nonneg hx r) (by positivity)
  linarith only [ht, hb', hcost]

private lemma charge_scaled {m x b p C r s q : ℝ} (hm : 1 ≤ m) (hx : 0 ≤ x)
    (hb : 0 ≤ b) (hp : b ≤ p) (hC : 0 ≤ C) (hr : 0 ≤ r) (hqs : q ≤ s)
    (hxb : x ≤ b + C*m^q) (hcap : p ≤ m^s) :
    x^(r+1) ≤ b * p^r + ((r+1)*C*(1+C)^r) * m^(q+s*r) := by
  have hm0 : 0 < m := by linarith
  have hu : x ≤ (1+C)*m^s := by
    rw [add_mul, one_mul]
    exact hxb.trans (add_le_add (hp.trans hcap)
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hm hqs) hC))
  refine (charge hx hb hp (by positivity) hr hxb hu).trans (le_of_eq ?_)
  rw [mul_rpow (by positivity : (0:ℝ) ≤ 1+C) (rpow_nonneg hm0.le s),
    rpow_add hm0 q, rpow_mul hm0.le s r]
  ring

def fee (C : ℝ) : ℝ := C + 7/4*C*(1+C)^(3/4:ℝ) + 84*2^(83:ℝ)

theorem fee_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ fee C := by
  unfold fee
  positivity

/-- `a,b,c` are counts strictly on one side before detouring, `v',p',h'`
are actual child counts. `C` bounds both types of O(√m) error. -/
theorem cut_charge {m C p h a b c v' p' h' : ℝ}
    (hm : 1 ≤ m) (hC : 0 ≤ C) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbp : b ≤ p) (hch : c ≤ h) (hsize : p^(7/4:ℝ) + h^(84:ℝ) ≤ m)
    (hp' : 0 ≤ p') (hh' : 0 ≤ h') (hv : v' ≤ a + C*m^(1/2:ℝ))
    (hp : p' ≤ b + C*m^(1/2:ℝ)) (hh : h' ≤ c + 1) :
    v' + p'^(7/4:ℝ) + h'^(84:ℝ) ≤
      a + b*p^(3/4:ℝ) + c*h^(83:ℝ) + fee C * m^(83/84:ℝ) := by
  have p0 := hb.trans hbp
  have h0 := hc.trans hch
  have pc : p ≤ m^(4/7:ℝ) := from_power (r := 7/4) p0 (by norm_num) (by norm_num)
    (by linarith only [hsize, rpow_nonneg h0 (84:ℝ)])
  have hhcap : h ≤ m^(1/84:ℝ) := from_power (r := 84) h0 (by norm_num) (by norm_num)
    (by linarith only [hsize, rpow_nonneg p0 (7/4)])
  have ep := charge_scaled hm hp' hb hbp hC (show (0:ℝ) ≤ 3/4 by norm_num)
    (by norm_num) hp pc
  have eh := charge_scaled (q := 0) hm hh' hc hch zero_le_one (show (0:ℝ) ≤ 83 by norm_num)
    (by norm_num) (by simpa using hh) hhcap
  rw [show (3/4:ℝ)+1 = 7/4 by norm_num,
      show (1/2:ℝ) + 4/7*(3/4) = 13/14 by norm_num] at ep
  rw [show (83:ℝ)+1 = 84 by norm_num, mul_one, one_add_one_eq_two,
      show (0:ℝ)+1/84*83 = 83/84 by norm_num] at eh
  have hdom := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hm (show (13/14:ℝ) ≤ 83/84 by norm_num))
    (show (0:ℝ) ≤ 7/4*C*(1+C)^(3/4:ℝ) by positivity)
  have hvdom := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hm (show (1/2:ℝ) ≤ 83/84 by norm_num)) hC
  unfold fee
  linarith only [hv, hvdom, ep, eh, hdom]

private lemma eventually_smaller (C : ℝ) {a b ε : ℝ} (h : a < b) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, C * m^a ≤ ε * m^b := by
  have hlim : Tendsto (fun m : ℝ => C*m^(-(b-a))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr h)).const_mul C
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_le_const hε] with m hm hsmall
  have he := mul_le_mul_of_nonneg_right hsmall (rpow_nonneg hm.le b)
  rw [mul_assoc, ← rpow_add hm, show -(b-a)+b = a by ring] at he
  exact he

def V (m : ℝ) : ℝ := m * (1 - (1/2)*m^(-(1/168:ℝ)))
def trim (m : ℝ) : ℝ := m^(-(1/42:ℝ))
def usable (m : ℝ) : ℝ := (1 - 4*trim m) * (1 - 2*trim m)^2 * V m

private lemma pad {m w₁ w₂ W₁ W₂ e : ℝ} (he : 0 ≤ e) (he' : e ≤ m/12)
    (ha : w₁ ≤ W₁+e) (hb : w₂ ≤ W₂+e) (h₁ : W₁ ≤ 2*m/3) (h₂ : W₂ ≤ 2*m/3)
    (hs : W₁+W₂ ≤ m) :
    max w₁ (m/4) ≤ 3/4*m ∧ max w₂ (m/4) ≤ 3/4*m ∧
    max w₁ (m/4) + max w₂ (m/4) ≤ m+2*e := by
  refine ⟨max_le (by linarith) (by linarith), max_le (by linarith) (by linarith), ?_⟩
  rcases max_choice w₁ (m/4) with h | h <;> rcases max_choice w₂ (m/4) with k | k <;>
    rw [h, k] <;> linarith

private lemma usable_lower {m : ℝ} (hm : 1 ≤ m) (ht : trim m ≤ 1/8) :
    V m - 8*m^(41/42:ℝ) ≤ usable m := by
  have hm0 : 0 < m := by linarith
  have ht0 : 0 ≤ trim m := by unfold trim; positivity
  have hv : 0 ≤ V m := mul_nonneg hm0.le (by
    linarith [rpow_le_one_of_one_le_of_nonpos hm (show -(1/168:ℝ) ≤ 0 by norm_num)])
  have hv' : V m ≤ m := by
    unfold V
    exact mul_le_of_le_one_right hm0.le (sub_le_self _ (by positivity))
  have hpoly : 1 - 8*trim m ≤ (1-4*trim m)*(1-2*trim m)^2 := by
    linarith only [mul_nonneg (sq_nonneg (trim m)) (show 0 ≤ 20-16*trim m by linarith)]
  have he : trim m * m = m^(41/42:ℝ) := by
    unfold trim
    rw [← rpow_add_one hm0.ne', show -(1/42:ℝ)+1=41/42 by norm_num]
  unfold usable
  linarith only [mul_le_mul_of_nonneg_right hpoly hv,
    mul_le_mul_of_nonneg_left hv' ht0, he]

private lemma individual {m u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hub : u ≤ 3/4*m)
    (hroom : (u+v) * (1 - (1/2)*(3/4*m)^(-(1/168:ℝ))) ≤ usable m) :
    V u ≤ u/(u+v) * usable m := by
  have hb := rpow_le_rpow_of_nonpos hu hub (show -(1/168:ℝ) ≤ 0 by norm_num)
  have he : u/(u+v)*(u+v) = u := div_mul_cancel₀ _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hroom (show 0 ≤ u/(u+v) by positivity))
  rw [← mul_assoc, he]
  exact mul_le_mul_of_nonneg_left (by linarith only [hb]) hu.le

/-- Every split satisfying the weighted separator bounds fits *both*
children in their proportional shares after the six slabs and central gap. -/
theorem proportional_room (E : ℝ) (hE : 0 ≤ E) :
    ∀ᶠ m : ℝ in atTop, ∀ {w₁ w₂ W₁ W₂ : ℝ},
      W₁+W₂ ≤ m → W₁ ≤ 2*m/3 → W₂ ≤ 2*m/3 →
      w₁ ≤ W₁+E*m^(83/84:ℝ) → w₂ ≤ W₂+E*m^(83/84:ℝ) →
      let u := max w₁ (m/4)
      let v := max w₂ (m/4)
      1 ≤ u ∧ 1 ≤ v ∧ u ≤ 3/4*m ∧ v ≤ 3/4*m ∧ trim m ≤ 1/8 ∧
      V u ≤ u/(u+v)*usable m ∧ V v ≤ v/(u+v)*usable m := by
  let k := (3/4:ℝ)^(-(1/168:ℝ))
  have hk : 1 < k := one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num) (by norm_num)
  have hε : 0 < (k-1)/4 := by linarith
  filter_upwards [eventually_ge_atTop 4,
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/42 by norm_num)).eventually_le_const
      (show (0:ℝ) < 1/8 by norm_num),
    eventually_smaller E (show (83/84:ℝ) < 1 by norm_num) (show (0:ℝ) < 1/12 by norm_num),
    eventually_smaller (2*E) (show (83/84:ℝ) < 167/168 by norm_num) hε,
    eventually_smaller 8 (show (41/42:ℝ) < 167/168 by norm_num) hε] with m hm ht he hfee hgap
  intro w₁ w₂ W₁ W₂ hs h₁ h₂ ha hb
  let u := max w₁ (m/4)
  let v := max w₂ (m/4)
  have hu : 1 ≤ u := le_max_of_le_right (by linarith)
  have hv : 1 ≤ v := le_max_of_le_right (by linarith)
  have hm0 : 0 < m := by linarith
  have hq : 0 ≤ E * m^(83/84:ℝ) := by positivity
  rw [rpow_one] at he
  obtain ⟨hub, hvb, hsum⟩ := pad hq (by linarith only [he]) ha hb h₁ h₂ hs
  have hfrac := rpow_le_one_of_one_le_of_nonpos (show (1:ℝ) ≤ 3/4*m by linarith)
    (show -(1/168:ℝ) ≤ 0 by norm_num)
  have hden : 0 ≤ 1 - (1/2)*(3/4*m)^(-(1/168:ℝ)) := by linarith only [hfrac]
  have hden' : 1 - (1/2)*(3/4*m)^(-(1/168:ℝ)) ≤ 1 := sub_le_self _ (by positivity)
  have hpow : m * (3/4*m)^(-(1/168:ℝ)) = k * m^(167/168:ℝ) := by
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 3/4) hm0.le, mul_left_comm,
      mul_comm m, ← rpow_add_one hm0.ne', show -(1/168:ℝ)+1=167/168 by norm_num]
  have hvform : V m = m - (1/2)*m^(167/168:ℝ) := by
    unfold V
    rw [show (167/168:ℝ) = -(1/168:ℝ) + 1 by norm_num, rpow_add_one hm0.ne']
    ring
  have hroom : (u+v) * (1 - (1/2)*(3/4*m)^(-(1/168:ℝ))) ≤ usable m := by
    refine (mul_le_mul_of_nonneg_right hsum hden).trans ?_
    refine le_trans ?_ (usable_lower (by linarith : 1 ≤ m) ht)
    linarith only [mul_le_mul_of_nonneg_left hden' hq, hpow, hvform, hfee, hgap]
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  exact ⟨hu, hv, hub, hvb, ht, individual hu0 hv0 hub hroom,
    individual hv0 hu0 hvb (by rwa [add_comm v u]) |>.trans_eq (by rw [add_comm v u])⟩

/-- The absolute geometric routing constant fits into the reserved slab.
`r` may be taken to be ceil(m^(2/7)). -/
theorem gap_width : ∀ᶠ m : ℝ in atTop, ∀ {h r : ℝ},
    0 ≤ h → h^(84:ℝ) ≤ m → 0 ≤ r → r ≤ m^(2/7:ℝ) + 1 →
    1000 * (1000 * (h+2) * (1000*r)) ≤ trim m * (m/128)^(1/3:ℝ) := by
  filter_upwards [eventually_ge_atTop 1, eventually_smaller 6000000000
    (show (25/84:ℝ) < 26/84 by norm_num) (show (0:ℝ) < 1/128^(1/3:ℝ) by positivity)]
    with m hm hcap
  intro h r hh hs hr hu
  have hm0 : 0 < m := by linarith
  have hbound : h ≤ m^(1/84:ℝ) := from_power hh (by norm_num) (by norm_num) hs
  have h1 : h+2 ≤ 3*m^(1/84:ℝ) := by
    linarith [one_le_rpow hm (show (0:ℝ) ≤ 1/84 by norm_num)]
  have h2 : r ≤ 2*m^(2/7:ℝ) := by
    linarith [one_le_rpow hm (show (0:ℝ) ≤ 2/7 by norm_num)]
  have hp : m^(1/84:ℝ)*m^(2/7:ℝ) = m^(25/84:ℝ) := by
    rw [← rpow_add hm0, show (1/84:ℝ)+2/7 = 25/84 by norm_num]
  have hg : trim m * (m/128)^(1/3:ℝ) = (1/128^(1/3:ℝ))*m^(26/84:ℝ) := by
    unfold trim
    rw [div_rpow hm0.le (by norm_num : (0:ℝ) ≤ 128), ← mul_div_assoc, ← rpow_add hm0,
        show -(1/42:ℝ) + 1/3 = 26/84 by norm_num]
    ring
  rw [hg]
  linarith only [hp, hcap, mul_le_mul h1 h2 hr (by positivity)]

#print axioms cut_charge
#print axioms proportional_room
#print axioms gap_width

end Diao

end
