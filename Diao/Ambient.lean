module

public import Diao.Tube
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Module

/-!
Extend the change of curve to a time-preserving homeomorphism of all of
[0,1] × E. Each small displacement has Lipschitz constant less than one.
The fixed point estimate proves joint continuity of its inverse.
-/

public section

open Filter Set Topology
open scoped NNReal

noncomputable section
namespace Diao

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma small_displacement [CompleteSpace E] {V : E → E} {K : ℝ≥0}
    (h : LipschitzWith K V) (hk : K < 1) :
    ∃ H : unitInterval × E ≃ₜ unitInterval × E,
      ∀ r x, H (r,x) = (r,x + (r:ℝ) • V x) := by
  let F (q : unitInterval × E) (x : E) := q.2 - (q.1:ℝ) • V x
  have hc (q : unitInterval × E) : ContractingWith K (F q) := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    unfold F
    rw [dist_sub_left, dist_smul₀, Real.norm_of_nonneg q.1.property.1]
    exact (mul_le_of_le_one_left dist_nonneg q.1.property.2).trans (h.dist_le_mul x y)
  let W (q : unitInterval × E) := ContractingWith.fixedPoint (F q) (hc q)
  have fixed (q) : F q (W q) = W q := (hc q).fixedPoint_isFixedPt
  have ct : Continuous fun q : unitInterval × E => (q.1:ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have cw : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have bound : Continuous fun z => dist (W q) (F z (W q)) / (1-(K:ℝ)) :=
      (continuous_const.dist (continuous_snd.sub (ct.smul continuous_const))).div_const _
    have ht := bound.tendsto q
    simp only [fixed, dist_self, zero_div] at ht
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => dist_nonneg) (fun z => ?_)
    rw [dist_comm]
    exact (hc z).dist_fixedPoint_le (W q)
  refine ⟨{
    toFun := fun q => (q.1, q.2 + (q.1:ℝ) • V q.2)
    invFun := fun q => (q.1, W q)
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := continuous_fst.prodMk
      (continuous_snd.add (ct.smul (h.continuous.comp continuous_snd)))
    continuous_invFun := continuous_fst.prodMk cw }, fun _ _ => rfl⟩
  · rintro ⟨r,x⟩
    exact Prod.ext rfl ((hc (r, x+(r:ℝ) • V x)).fixedPoint_unique
      (show x + (r:ℝ) • V x - (r:ℝ) • V x = x by simp)).symm
  intro q
  exact Prod.ext rfl (sub_eq_iff_eq_add.mp (fixed q)).symm

private lemma extend_displacement [FiniteDimensional ℝ E] {J : ℝ≥0} {p v : ℝ → E}
    (hl : ∀ s t, dist (v s) (v t) ≤ (J:ℝ)*dist (p s) (p t)) :
    ∃ V : E → E, LipschitzWith (lipschitzExtensionConstant E * J) V ∧
      ∀ s, V (p s) = v s := by
  let f (x : E) := v (Function.invFun p x)
  have he (s) : f (p s) = v s := by
    have h := hl (Function.invFun p (p s)) s
    rw [Function.invFun_eq (show ∃ t, p t = p s from ⟨s,rfl⟩), dist_self, mul_zero] at h
    exact dist_le_zero.mp h
  have hf : LipschitzOnWith J f (range p) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    rw [he, he]
    exact hl s t
  obtain ⟨V,hV,agree⟩ := hf.extend_finite_dimension
  exact ⟨V,hV,fun s => (agree (mem_range_self s)).symm.trans (he s)⟩

variable [CompleteSpace E] {γ : ℝ → E} {L a δ ε r : ℝ}

private lemma Control.displacement_lip (h : Control γ L a δ) (hL : 0 < L)
    (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < ε) (hsmall : ε < δ/2) (hfar : 2*ε ≤ a*δ/4)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (s t : ℝ) :
    dist (avg γ ε s - γ s) (avg γ ε t - γ t) ≤ 2/a * dist (move γ ε r s) (move γ ε r t) := by
  let p := move γ ε r
  let v (x : ℝ) := avg γ ε x - γ x
  have short {x y : ℝ} (hx : x ≤ y) (hy : y-x ≤ L/2) :
      dist (v x) (v y) ≤ 2/a * dist (p x) (p y) := by
    rw [dist_comm, dist_comm (p x), dist_eq_norm, dist_eq_norm]
    have hc := h.isotopy_chords he hsmall hfar hr hr' hx hy
    rcases le_total (y-x) (δ/2) with hd | hd
    · have h₁ : ‖avg γ ε y - avg γ ε x‖ ≤ y-x := by
        have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z _ => (h.derivative ε z).hasDerivWithinAt)
          (fun z _ => (h.speed he (by linarith) z).2) (convex_univ (𝕜 := ℝ))
          (mem_univ x) (mem_univ y)
        rwa [one_mul, Real.norm_of_nonneg (sub_nonneg.mpr hx)] at hb
      have h₂ := h.short y x
      rw [abs_of_nonneg (sub_nonneg.mpr hx)] at h₂
      unfold v p
      rw [sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith only [hc.1 hd]
    have hv : ‖v y - v x‖ ≤ a*δ/4 := by
      refine (norm_sub_le _ _).trans ((add_le_add (h.close he y) (h.close he x)).trans ?_)
      linarith only [hfar]
    exact (hv.trans (hc.2 hd)).trans
      (le_mul_of_one_le_left (norm_nonneg _) ((one_le_div ha).mpr (by linarith)))
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hL t (s-L/2)
  let y := t-m • L
  have hp : p y = p t := by
    unfold p move y
    rw [(h.period.zsmul m).sub_eq, ((h.repeats ε).1.zsmul m).sub_eq]
  have hv : v y = v t := by
    unfold v y
    rw [(h.period.zsmul m).sub_eq, ((h.repeats ε).1.zsmul m).sub_eq]
  change dist (v s) (v t) ≤ 2/a * dist (p s) (p t)
  rw [← hp, ← hv]
  rcases le_total s y with hl | hl
  · exact short hl (by unfold y; linarith [hm.2])
  rw [dist_comm, dist_comm (p s)]
  exact short hl (by unfold y; linarith [hm.1])

/-- Ambient isotopy, with a jointly continuous inverse. The intermediate
cores need not follow the straight interpolation, only the endpoint is fixed. -/
theorem Control.ambient [FiniteDimensional ℝ E] (h : Control γ L a δ) (hL : 0 < L)
    (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < ε) (hsmall : ε < δ/2) (hfar : 2*ε ≤ a*δ/4) :
    ∃ H : unitInterval × E ≃ₜ unitInterval × E, (∀ q, (H q).1 = q.1) ∧
      (∀ x, H (0,x) = (0,x)) ∧ ∀ s, H (1,γ s) = (1,avg γ ε s) := by
  let J : ℝ≥0 := ⟨2/a, by positivity⟩
  let K := lipschitzExtensionConstant E * J
  obtain ⟨N,hN⟩ := exists_nat_gt (K:ℝ)
  have hn : (0:ℝ) < N := (NNReal.coe_nonneg K).trans_lt hN
  let d := (N:ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hn
  have hdN : (N:ℝ)*d = 1 := mul_inv_cancel₀ hn.ne'
  let k : ℝ≥0 := ⟨d,hd.le⟩ * K
  have hk : k < 1 := by
    apply NNReal.coe_lt_coe.mp
    change (N:ℝ)⁻¹ * K < 1
    rwa [inv_mul_lt_iff₀ hn, mul_one]
  have build (j : ℕ) (hj : j ≤ N) :
      ∃ H : unitInterval × E ≃ₜ unitInterval × E, (∀ q, (H q).1 = q.1) ∧
        (∀ x, H (0,x) = (0,x)) ∧ ∀ s, H (1,γ s) = (1,move γ ε (j*d) s) := by
    induction j with
    | zero =>
      refine ⟨Homeomorph.refl _,fun _ => rfl,fun _ => rfl,fun _ => ?_⟩
      simp [move]
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      have hr : (j:ℝ)*d ≤ 1 := (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hj') hd.le).trans_eq hdN
      obtain ⟨H,time,start,stop⟩ := ih hj'
      obtain ⟨V,hV,agree⟩ := extend_displacement (J := J)
        (h.displacement_lip hL ha ha' he hsmall hfar (by positivity) hr)
      have hstep : LipschitzWith k (fun x => d • V x) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [dist_smul₀, Real.norm_of_nonneg hd.le]
        change d * _ ≤ d * (K:ℝ) * _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hV.dist_le_mul x y) hd.le
      obtain ⟨G,hG⟩ := small_displacement hstep hk
      have gt (q) : (G q).1 = q.1 := by rcases q with ⟨r,x⟩; rw [hG]
      refine ⟨H.trans G, fun q => (gt (H q)).trans (time q), ?_, ?_⟩
      · intro x
        rw [Homeomorph.trans_apply, start, hG]
        simp
      intro s
      rw [Homeomorph.trans_apply, stop, hG, agree]
      congr 1
      rw [show ((1:unitInterval):ℝ) = 1 by rfl, one_smul, Nat.cast_succ]
      unfold move
      module
  obtain ⟨H,time,start,stop⟩ := build N le_rfl
  exact ⟨H,time,start,fun s => by simpa [hdN, move] using stop s⟩

#print axioms Control.ambient

end Diao
end
