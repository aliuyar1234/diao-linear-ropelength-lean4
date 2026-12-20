module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The C¹,¹ version of the smoothing argument. The kernel is the uniform
probability measure on [0,ε], so the derivative is an explicit chord.
No C² assumption on the input curve or pre-existing tube is used.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped InnerProductSpace

noncomputable section
namespace Diao

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {L a δ ε ρ : ℝ}

/-- All strands in a δ-ball about a point of the curve belong to a single
directed arc. The arc can cross the seam of the periodic parametrization. -/
structure Cover (γ : ℝ → E) (L a δ : ℝ) : Prop where
  period : Function.Periodic γ L
  short : ∀ s t, ‖γ s - γ t‖ ≤ |s-t|
  chart : ∀ s, ∃ (l r : ℝ) (e : E), l ≤ s ∧ s ≤ r ∧ r < l+L ∧ ‖e‖ = 1 ∧
    (∀ u v, l ≤ u → u ≤ v → v ≤ r → a*(v-u) ≤ ⟪e, γ v - γ u⟫_ℝ) ∧
    ∀ t, ‖γ t - γ s‖ < δ → ∃ k : ℤ, t - k • L ∈ Icc l r

/-- Chord and cone estimates in parameter space used by the smoothing. -/
structure Control (γ : ℝ → E) (L a δ : ℝ) : Prop where
  period : Function.Periodic γ L
  short : ∀ s t, ‖γ s - γ t‖ ≤ |s-t|
  far : ∀ s t, δ/2 ≤ t-s → t-s ≤ L/2 → a*δ/2 ≤ ‖γ t - γ s‖
  cone : ∀ s t, s ≤ t → t-s < δ → ∃ e : E, ‖e‖ = 1 ∧
    ∀ u v, s ≤ u → u ≤ v → v ≤ t → a*(v-u) ≤ ⟪e, γ v - γ u⟫_ℝ

def avg (γ : ℝ → E) (ε x : ℝ) : E := ε⁻¹ • ∫ u in (0:ℝ)..ε, γ (x+u)
def vel (γ : ℝ → E) (ε x : ℝ) : E := ε⁻¹ • (γ (x+ε) - γ x)
def move (γ : ℝ → E) (ε r x : ℝ) : E := (1-r) • γ x + r • avg γ ε x

lemma Control.cont (h : Control γ L a δ) : Continuous γ := by
  have hl : LipschitzWith 1 γ := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_eq_norm] using h.short x y
  exact hl.continuous

theorem Control.repeats (h : Control γ L a δ) (ε : ℝ) :
    Function.Periodic (avg γ ε) L ∧ Function.Periodic (vel γ ε) L := by
  have e (x u : ℝ) : γ (x+L+u) = γ (x+u) := by rw [add_right_comm, h.period]
  constructor
  · intro x
    simp only [avg, e]
  intro x
  rw [vel, vel, e, h.period]

theorem Control.derivative [CompleteSpace E] (h : Control γ L a δ) (ε x : ℝ) :
    HasDerivAt (avg γ ε) (vel γ ε x) x := by
  let F (z : ℝ) := ∫ u in (0:ℝ)..z, γ u
  have hF (z : ℝ) : HasDerivAt F (γ z) z :=
    integral_hasDerivAt_right (h.cont.intervalIntegrable _ _)
      (h.cont.stronglyMeasurableAtFilter _ _) h.cont.continuousAt
  have eq : avg γ ε = fun z => ε⁻¹ • (F (z+ε) - F z) := by
    funext z
    unfold avg F
    rw [integral_comp_add_left, add_zero,
      integral_interval_sub_left (h.cont.intervalIntegrable _ _) (h.cont.intervalIntegrable _ _)]
  have hd := (hF (x+ε)).scomp x ((hasDerivAt_id' x).add_const ε)
  rw [eq]
  simpa only [Function.comp_def, one_smul, Pi.sub_def, Pi.smul_def, vel] using
    (hd.sub (hF x)).const_smul ε⁻¹

theorem Control.vel_lip (h : Control γ L a δ) (he : 0 < ε) (x y : ℝ) :
    ‖vel γ ε x - vel γ ε y‖ ≤ (2/ε)*|x-y| := by
  have h1 := h.short (x+ε) (y+ε)
  rw [add_sub_add_right_eq_sub] at h1
  unfold vel
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he),
      sub_sub_sub_comm]
  calc
    _ ≤ ε⁻¹ * (|x-y| + |x-y|) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add h1 (h.short x y))) (by positivity)
    _ = _ := by ring

private lemma projected_le {e : E} (he : ‖e‖ = 1) (w : E) : ⟪e,w⟫_ℝ ≤ ‖w‖ := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm e w)
  rwa [he, one_mul] at h

private lemma periods (hL : 0 < L) (k : ℤ) : k • L ≤ 0 ∨ L ≤ k • L := by
  rw [zsmul_eq_mul]
  rcases le_or_gt k 0 with h | h
  · exact .inl (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hL.le)
  have hk : (1:ℤ) ≤ k := Int.add_one_le_of_lt h
  exact .inr (le_mul_of_one_le_left hL.le (by exact_mod_cast hk))

theorem Cover.control (h : Cover γ L a δ) (hL : 0 < L)
    (ha : 0 < a) (ha' : a ≤ 1) (hd : 0 < δ) : Control γ L a δ := by
  refine ⟨h.period,h.short,?_,?_⟩
  · intro s t lo hi
    by_contra! small
    obtain ⟨l,r,e,ls,sr,_,he,proj,chart⟩ := h.chart s
    obtain ⟨k,lk,kr⟩ := chart t (by nlinarith)
    have chord : a*|t - k • L - s| ≤ ‖γ t - γ s‖ := by
      rw [← (h.period.zsmul k).sub_eq t]
      rcases le_total s (t - k • L) with h₁ | h₁
      · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
        exact (proj _ _ ls h₁ kr).trans (projected_le he _)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₁), norm_sub_rev]
      exact (proj _ _ lk h₁ sr).trans (projected_le he _)
    have gap : δ/2 ≤ |t - k • L - s| := by
      rcases periods hL k with h₁ | h₁
      · exact le_trans (by linarith : δ/2 ≤ t - k • L - s) (le_abs_self _)
      exact le_trans (by linarith : δ/2 ≤ -(t - k • L - s)) (neg_le_abs _)
    linarith only [chord, small, mul_le_mul_of_nonneg_left gap ha.le]
  intro s t hs ht
  obtain ⟨l,r,e,ls,sr,hl,he,proj,chart⟩ := h.chart s
  -- A short forward interval cannot jump to the next translate of the arc.
  have tr : t ≤ r := by
    by_contra! hrt
    obtain ⟨x,rx,hx⟩ := exists_between (lt_min hrt hl)
    obtain ⟨xt,xl⟩ := lt_min_iff.mp hx
    have close := h.short x s
    rw [abs_of_nonneg (by linarith : 0 ≤ x-s)] at close
    obtain ⟨k,lk,kr⟩ := chart x (by linarith)
    rcases periods hL k with h₁ | h₁ <;> linarith
  exact ⟨e,he,fun u v su uv vt => proj u v (ls.trans su) uv (vt.trans tr)⟩

theorem Control.speed (h : Control γ L a δ) (he : 0 < ε) (hd : ε < δ) (x : ℝ) :
    a ≤ ‖vel γ ε x‖ ∧ ‖vel γ ε x‖ ≤ 1 := by
  have hx : x ≤ x+ε := by linarith
  obtain ⟨e, he', hc⟩ := h.cone x (x+ε) hx (by linarith)
  have hlo := (hc x (x+ε) le_rfl hx le_rfl).trans (projected_le he' _)
  have hhi := h.short (x+ε) x
  rw [add_sub_cancel_left] at hlo hhi
  rw [abs_of_pos he] at hhi
  rw [vel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he),
    inv_mul_eq_div, le_div_iff₀ he, div_le_iff₀ he, one_mul]
  exact ⟨hlo,hhi⟩

variable [CompleteSpace E]

lemma Control.close (h : Control γ L a δ) (he : 0 < ε) (x : ℝ) :
    ‖avg γ ε x - γ x‖ ≤ ε := by
  have hi : Continuous (fun u => γ (x+u)) := h.cont.comp (continuous_const.add continuous_id)
  have heq : avg γ ε x - γ x = ε⁻¹ • ∫ u in (0:ℝ)..ε, γ (x+u) - γ x := by
    rw [integral_sub (hi.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_sub, inv_smul_smul₀ he.ne']
    rfl
  have hb : ∀ u ∈ uIoc 0 ε, ‖γ (x+u) - γ x‖ ≤ ε := by
    rw [uIoc_of_le he.le]
    intro u hu
    have := h.short (x+u) x
    rw [add_sub_cancel_left, abs_of_pos hu.1] at this
    exact this.trans hu.2
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he), inv_mul_eq_div,
    div_le_iff₀ he]
  simpa only [sub_zero, abs_of_pos he] using intervalIntegral.norm_integral_le_of_norm_le_const hb

private lemma Control.projected (h : Control γ L a δ) (he : 0 < ε) {s t : ℝ} (e : E)
    (hc : ∀ u ∈ Icc 0 ε, a*(t-s) ≤ ⟪e, γ (t+u)-γ (s+u)⟫_ℝ) :
    a*(t-s) ≤ ⟪e, avg γ ε t - avg γ ε s⟫_ℝ := by
  have hi (x : ℝ) : Continuous (fun u => γ (x+u)) := h.cont.comp (continuous_const.add continuous_id)
  let T := innerSL ℝ e
  have hj : Continuous (fun u => γ (t+u) - γ (s+u)) := (hi t).sub (hi s)
  have hi' := (T.continuous.comp hj).intervalIntegrable 0 ε (μ := volume)
  have hmono := integral_mono_on he.le (intervalIntegrable_const (c := a*(t-s))) hi' hc
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Function.comp_def,
    T.intervalIntegral_comp_comm (hj.intervalIntegrable _ _),
    integral_sub ((hi t).intervalIntegrable _ _) ((hi s).intervalIntegrable _ _)] at hmono
  unfold avg
  rw [← smul_sub, real_inner_smul_right, inv_mul_eq_div, le_div_iff₀ he, mul_comm]
  exact hmono

/-- Uniform lower chords throughout the straight interpolation, on every
positively oriented lift of a shorter parameter interval. -/
theorem Control.isotopy_chords (h : Control γ L a δ) (he : 0 < ε)
    (hsmall : ε < δ/2) (hfar : 2*ε ≤ a*δ/4) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {s t : ℝ} (hs : s ≤ t) (ht : t-s ≤ L/2) :
    (t-s ≤ δ/2 → a*(t-s) ≤ ‖move γ ε r t - move γ ε r s‖) ∧
    (δ/2 ≤ t-s → a*δ/4 ≤ ‖move γ ε r t - move γ ε r s‖) := by
  constructor
  · intro hst
    obtain ⟨e, hunit, hc⟩ := h.cone s (t+ε) (by linarith) (by linarith)
    have hc₀ := hc s t le_rfl hs (by linarith)
    have hc₁ := h.projected he (s := s) (t := t) e (by
      intro u hu
      have := hc (s+u) (t+u) (by linarith [hu.1]) (by linarith) (by linarith [hu.2])
      rwa [add_sub_add_right_eq_sub] at this)
    refine le_trans ?_ (projected_le hunit _)
    unfold move
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left hc₀ (sub_nonneg.mpr hr'),
      mul_le_mul_of_nonneg_left hc₁ hr]
  intro hst
  have hh (x : ℝ) : ‖move γ ε r x - γ x‖ ≤ ε := by
    rw [show move γ ε r x - γ x = r • (avg γ ε x - γ x) by unfold move; module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr').trans (h.close he x)
  have ht' := hh t
  rw [norm_sub_rev] at ht'
  linarith only [hfar, h.far s t hst ht, ht', hh s,
    norm_sub_le_norm_sub_add_norm_sub (γ t) (move γ ε r t) (γ s),
    norm_sub_le_norm_sub_add_norm_sub (move γ ε r t) (move γ ε r s) (γ s)]

-- Integrating the sum avoids dividing a vector-valued Taylor remainder by
-- the parameter increment, and works for a merely Lipschitz derivative.
lemma remainder_sum {f v : ℝ → E} {K s t : ℝ} (hs : s ≤ t)
    (hd : ∀ x, HasDerivAt f (v x) x) (hv : Continuous v)
    (hl : ∀ x y, ‖v x - v y‖ ≤ K*|x-y|) :
    ‖f t - f s - (t-s) • v s‖ + ‖f t - f s - (t-s) • v t‖ ≤ K*(t-s)^2 := by
  have hi (y : ℝ) : Continuous (fun x => v x - v y) := hv.sub continuous_const
  have rem (y : ℝ) : ‖f t - f s - (t-s) • v y‖ ≤ ∫ x in s..t, ‖v x - v y‖ := by
    have h := intervalIntegral.norm_integral_le_integral_norm hs
      (f := fun x => v x - v y) (μ := volume)
    rwa [integral_sub (hv.intervalIntegrable _ _) intervalIntegrable_const,
      integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hv.intervalIntegrable _ _),
      intervalIntegral.integral_const] at h
  refine (add_le_add (rem s) (rem t)).trans ?_
  have i₁ := (hi s).norm.intervalIntegrable s t (μ := volume)
  have i₂ := (hi t).norm.intervalIntegrable s t (μ := volume)
  rw [← integral_add i₁ i₂]
  refine (integral_mono_on hs (i₁.add i₂) (intervalIntegrable_const (c := K*(t-s))) ?_).trans ?_
  · intro x hx
    have hs' := hl x s
    have ht' := hl x t
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hs'
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)] at ht'
    change ‖v x - v s‖ + ‖v x - v t‖ ≤ K*(t-s)
    linarith only [hs', ht']
  rw [intervalIntegral.integral_const, smul_eq_mul]
  exact le_of_eq (by ring)

omit [CompleteSpace E] in
private lemma normal_inequality {w u v p q : E} {d : ℝ} (heq : w = u-v)
    (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) (hp : ⟪p,u⟫_ℝ = 0) (hq : ⟪q,v⟫_ℝ = 0) :
    ‖w‖^2 ≤ (‖w - d • p‖ + ‖w - d • q‖)*ρ := by
  have hi : ‖w‖^2 = ⟪w - d • p,u⟫_ℝ - ⟪w - d • q,v⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      hp, hq, mul_zero, sub_zero, sub_zero, ← inner_sub_right, ← heq, real_inner_self_eq_norm_sq]
  have h₁ := (abs_real_inner_le_norm (w - d • p) u).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have h₂ := (abs_real_inner_le_norm (w - d • q) v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  linarith only [hi, (abs_le.mp h₁).2, (abs_le.mp h₂).1]

/-- Only chords of length at most the tube diameter need a lower bound
in terms of parameter distance. Check the shorter lift, including the seam. -/
theorem normal_injective {f v : ℝ → E} {K : ℝ}
    (fp : Function.Periodic f L) (vp : Function.Periodic v L)
    (hd : ∀ x, HasDerivAt f (v x) x) (hv : Continuous v)
    (hl : ∀ x y, ‖v x - v y‖ ≤ K*|x-y|) (ha : 0 < a) (hr : 0 < ρ) (hc : ρ*K < a^2)
    (chord : ∀ x y, x ∈ Ico 0 L → x < y → y-x ≤ L/2 → ‖f y - f x‖ ≤ 2*ρ →
      a*(y-x) ≤ ‖f y - f x‖)
    {s t : ℝ} (hs : s ∈ Ico 0 L) (ht : t ∈ Ico 0 L) {u w : E}
    (hu : ‖u‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) (hp : ⟪v s,u⟫_ℝ = 0)
    (hq : ⟪v t,w⟫_ℝ = 0) (hit : f s + u = f t + w) : s = t ∧ u = w := by
  have short : ∀ {x y : ℝ} {p q : E}, x ∈ Ico 0 L → x < y → y-x ≤ L/2 →
      ‖p‖ ≤ ρ → ‖q‖ ≤ ρ → ⟪v x,p⟫_ℝ = 0 → ⟪v y,q⟫_ℝ = 0 → f x + p ≠ f y + q := by
    intro x y p q hx hxy hlen h₁ h₂ h₃ h₄ eq
    have e : f y - f x = p - q := by
      rw [← add_sub_add_right_eq_sub _ _ q, ← eq, add_sub_add_left_eq_sub]
    have hsep := chord x y hx hxy hlen (by
      rw [e, two_mul]; exact (norm_sub_le p q).trans (add_le_add h₁ h₂))
    have hle := (normal_inequality (d := y-x) e h₁ h₂ h₃ h₄).trans
      (mul_le_mul_of_nonneg_right (remainder_sum hxy.le hd hv hl) hr.le)
    have hlo := pow_le_pow_left₀ (mul_nonneg ha.le (sub_nonneg.mpr hxy.le)) hsep 2
    linarith only [hlo, hle, mul_lt_mul_of_pos_right hc (sq_pos_of_pos (sub_pos.mpr hxy))]
  have avoid : ∀ {x y : ℝ} {p q : E}, x ∈ Ico 0 L → y ∈ Ico 0 L → x < y →
      ‖p‖ ≤ ρ → ‖q‖ ≤ ρ → ⟪v x,p⟫_ℝ = 0 → ⟪v y,q⟫_ℝ = 0 → f x + p ≠ f y + q := by
    intro x y p q hx hy hxy h₁ h₂ h₃ h₄
    rcases le_total (y-x) (L/2) with hlen | hlen
    · exact short hx hxy hlen h₁ h₂ h₃ h₄
    have hyx : y < x+L := by linarith [hx.1,hy.2]
    have h₅ : ⟪v (x+L),p⟫_ℝ = 0 := by rw [vp x, h₃]
    have hn := short hy hyx (by linarith) h₂ h₁ h₄ h₅
    rw [fp x] at hn
    exact Ne.symm hn
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact (avoid hs ht hst hu hw hp hq hit).elim
  · exact ⟨rfl, add_left_cancel hit⟩
  exact (avoid ht hs hst hw hu hq hp hit.symm).elim

/-- The smoothed curve admits this *uniform* radius, independently of its period. -/
theorem Control.normal_injective (h : Control γ L a δ) (ha : 0 < a)
    (he : 0 < ε) (hsmall : ε < δ/2) (hfar : 2*ε ≤ a*δ/4)
    (hr : 0 < ρ) (hdiam : 2*ρ < a*δ/4) (hcurv : ρ*(2/ε) < a^2)
    {s t : ℝ} (hs : s ∈ Ico 0 L) (ht : t ∈ Ico 0 L) {u v : E}
    (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) (hp : ⟪vel γ ε s,u⟫_ℝ = 0)
    (hq : ⟪vel γ ε t,v⟫_ℝ = 0) (hit : avg γ ε s + u = avg γ ε t + v) :
    s = t ∧ u = v := by
  have hvc : Continuous (vel γ ε) :=
    ((h.cont.comp (continuous_id.add continuous_const)).sub h.cont).const_smul _
  obtain ⟨fp,vp⟩ := h.repeats ε
  refine Diao.normal_injective fp vp (h.derivative ε) hvc (h.vel_lip he) ha hr hcurv
    ?_ hs ht hu hv hp hq hit
  intro x y _ hxy hlen hclose
  have hc := h.isotopy_chords he hsmall hfar zero_le_one le_rfl hxy.le hlen
  simp only [move, sub_self, zero_smul, one_smul, zero_add] at hc
  exact hc.1 (le_of_not_ge fun hge => (hclose.trans_lt hdiam).not_ge (hc.2 hge))

#print axioms Cover.control
#print axioms Control.repeats
#print axioms Control.derivative
#print axioms Control.vel_lip
#print axioms Control.speed
#print axioms Control.isotopy_chords
#print axioms Control.normal_injective

end Diao
end
