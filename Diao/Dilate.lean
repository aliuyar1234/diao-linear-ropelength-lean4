module

public import Diao.Rows

/-!
Use homotheties of a folded section, including the unmarked portions and
both sides of the carrier. This is only used to *enlarge* a small port
inside a local converter. No already assembled diagram is scaled.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

variable {S a : ℝ} {n : ℕ} {p : Fin n → ℝ × ℝ}

namespace Square

private lemma turn_scale (k : ℤ) (a : ℝ) (p : ℝ × ℝ) :
    (turn ^ k) (a • p) = a • (turn ^ k) p := by
  have e : turn ^ k = turn ^ (k%4) := by
    calc
      _ = turn ^ (k%4+4*(k/4)) := by rw [Int.emod_add_mul_ediv]
      _ = _ := by rw [zpow_add,zpow_mul,turn_four,one_zpow,mul_one]
  rw [e]
  have u := Int.emod_nonneg k (by decide : (4:ℤ) ≠ 0)
  have v := Int.emod_lt_of_pos k (by decide : (0:ℤ) < 4)
  generalize k%4 = i at *
  interval_cases i <;> norm_num [pow_succ,IsometryEquiv.mul_apply,turn,Prod.smul_mk]

private lemma ramp_scale (ha : 0 < a) (S x h : ℝ) : ramp (a*S) (a*x) (a*h) = a*ramp S x h := by
  rw [ramp,ramp,mul_sub,mul_max_of_nonneg _ _ ha.le,mul_max_of_nonneg _ _ ha.le,mul_zero]
  congr 2 <;> ring

theorem place_scale (ha : 0 < a) (S s h : ℝ) :
    place (a*S) (a*s) (a*h) = a • place S s h := by
  simp only [place,show 2*(a*S) = a*(2*S) by ring,mul_div_mul_left _ _ ha.ne',
    show ∀ k : ℝ, a*s-k*(a*(2*S)) = a*(s-k*(2*S)) by intro; ring]
  rw [← turn_scale]
  congr 1
  simp only [side,along,Prod.smul_mk,smul_eq_mul,← mul_neg,ramp_scale ha]
  congr 1 <;> ring

theorem marks_scale (ha : 0 < a) (S : ℝ) (p : Fin n → ℝ × ℝ) (i : Fin n) :
    marks (a*S) (a • p) i = a • marks S p i := place_scale ha _ _ _

end Square

lemma Rim.weaken {d e : ℝ} (h : Rim S d p) (he : e ≤ d) : Rim S e p := by
  refine ⟨h.bounds,fun i j lt => ?_⟩
  obtain ⟨x,y⟩ := h.gaps i j lt
  exact ⟨⟨x.1,fun l => x.2 (l.trans_le he)⟩,y.1,fun l => y.2 (l.trans_le he)⟩

private lemma scaled_bounds {u x : ℝ} (ha : 0 < a) (hx : x ∈ Icc 0 u) :
    a*x ∈ Icc 0 (a*u) := ⟨mul_nonneg ha.le hx.1,mul_le_mul_of_nonneg_left hx.2 ha.le⟩

private lemma scaled_gap {d x y : ℝ} (ha : 1 ≤ a) (h : OrderedGap d x y) :
    OrderedGap d (a*x) (a*y) := by
  refine ⟨mul_pos (zero_lt_one.trans_le ha) h.1,fun ht => ?_⟩
  have hy := h.2 ((le_mul_of_one_le_left h.1.le ha).trans_lt ht)
  exact hy.trans (le_mul_of_one_le_left (by linarith) ha)

lemma Rim.enlarge {d : ℝ} (h : Rim S d p) (ha : 1 ≤ a) : Rim (a*S) d (a • p) := by
  have pos := zero_lt_one.trans_le ha
  constructor
  · intro i
    rw [show 16*(a*S) = a*(16*S) by ring,show a*S/8 = a*(S/8) by ring]
    exact ⟨scaled_bounds pos (h.bounds i).1,scaled_bounds pos (h.bounds i).2⟩
  intro i j lt
  obtain ⟨x,y⟩ := h.gaps i j lt
  simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_sub,
    show 8*(a*S) = a*(8*S) by ring]
  exact ⟨scaled_gap ha x,scaled_gap ha y⟩

namespace Belt

private lemma first_scale (a : ℝ) (p : Fin n → ℝ × ℝ) : first (a • p) = a • first p := by
  unfold first; split <;> simp

private lemma knot_scale (a S : ℝ) (p : Fin n → ℝ × ℝ) (i : ℕ) :
    knot (a*S) (a • p) i = a • knot S p i := by
  unfold knot
  split
  · rfl
  split
  · rw [smul_zero]
  simp only [first_scale,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.mk.injEq,and_true]
  ring

lemma abscissa_scale (a S : ℝ) (p : Fin n → ℝ × ℝ) (x : ℝ) :
    abscissa (a*S) (a • p) x = a*abscissa S p x := by
  simp only [abscissa,interp,knot_scale,Prod.smul_fst,smul_eq_mul,mul_add,Finset.mul_sum,
    ← mul_sub,mul_assoc]

def Profile.enlarge (f : Profile S p) (ha : 0 < a) : Profile (a*S) (a • p) where
  value x := a*f.value x
  cont := continuous_const.mul f.cont
  bounds x := by rw [mul_div_assoc]; exact scaled_bounds ha (f.bounds x)
  wraps := by rw [f.wraps]
  agrees i := by rw [f.agrees]; rfl

lemma band_scale (ha : 0 < a) (f : Profile S p) (x : ℝ) (w : unitInterval) :
    a⁻¹ • band (a*S) (a • p) (f.enlarge ha).value x w = band S p f.value x w := by
  have hd : depth (a*S) w = a * depth S w := by unfold depth; ring
  simp only [band,Profile.enlarge,abscissa_scale,hd,← mul_add,Square.place_scale ha,
    inv_smul_smul₀ ha.ne']

end Belt

#print axioms Square.place_scale
#print axioms Rim.enlarge
#print axioms Belt.band_scale

end Diao
end
