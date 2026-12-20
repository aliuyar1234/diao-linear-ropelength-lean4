module

public import Diao.Ambient
public import Diao.Partition
public import Diao.Encore
public import Diao.Unknot

/-!
The normal radius is the supremum for open normal disks. The crossing
number minimizes over regular projections in the ambient isotopy class.
`thick_representatives` constructs uniformly thick representatives for
all positive crossing counts. `ropelength` specializes to the minimum.
-/

@[expose] public section

open Function Set Topology MeasureTheory intervalIntegral
open scoped InnerProductSpace NNReal

noncomputable section
namespace Diao

private lemma avg_in_box {γ : ℝ → Space} {ε B : ℝ} (hc : Continuous γ) (he : 0 < ε)
    (hbox : ∀ s i, γ s i ∈ Icc 0 B) (s : ℝ) (i : Fin 3) : avg γ ε s i ∈ Icc 0 B := by
  let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hi : Continuous fun u => γ (s+u) := hc.comp (continuous_const.add continuous_id)
  change P (ε⁻¹ • ∫ u in (0:ℝ)..ε, γ (s+u)) ∈ Icc 0 B
  rw [P.map_smul, ← P.intervalIntegral_comp_comm (hi.intervalIntegrable _ _),
    smul_eq_mul, inv_mul_eq_div]
  refine ⟨div_nonneg (intervalIntegral.integral_nonneg he.le fun u _ => (hbox (s+u) i).1) he.le,
    (div_le_iff₀ he).mpr ?_⟩
  have hup := integral_mono_on he.le ((P.continuous.comp hi).intervalIntegrable _ _ (μ := volume))
    (intervalIntegrable_const (c := B)) (fun u _ => (hbox (s+u) i).2)
  rwa [Function.comp_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hup

/-- A controlled curve in a cube of side `B n^(1/3)` gives an ambient
isotopic regular C¹,¹ circle in that cube. The closed normal radius `ρ` and the
linear length/radius factor `C` are chosen *before* `n`, `L` and `γ`.
The normal disk bundle is over the quotient circle, including the seam. -/
theorem linear_of_box {a δ B : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hd : 0 < δ) (hB : 0 < B) :
    ∃ C > (0:ℝ), ∃ ρ > (0:ℝ), ∀ {n L : ℝ} {γ : ℝ → Space},
      1 ≤ n → 0 < L → Control γ L a δ → (∀ s i, γ s i ∈ Icc 0 (B*n^(1/3:ℝ))) →
      ∃ (f v : ℝ → Space) (fp : Periodic f L) (vp : Periodic v L),
        (∀ x, HasDerivAt f (v x) x) ∧ (∃ K, LipschitzWith K v) ∧
        (∀ x, a ≤ ‖v x‖ ∧ ‖v x‖ ≤ 1) ∧ (∀ s i, f s i ∈ Icc 0 (B*n^(1/3:ℝ))) ∧
        (∃ H : unitInterval × Space ≃ₜ unitInterval × Space, (∀ q, (H q).1 = q.1) ∧
          (∀ x, H (0,x) = (0,x)) ∧ ∀ s, H (1,γ s) = (1,f s)) ∧
        IsClosedEmbedding (fun z : {z : AddCircle L × Space //
          ‖z.2‖ ≤ ρ ∧ ⟪vp.lift z.1,z.2⟫_ℝ = 0} => fp.lift z.val.1 + z.val.2) ∧
        (∫ s in (0:ℝ)..L, ‖v s‖) / ρ ≤ C*n := by
  let ε := a*δ/32
  let ρ := min (a*δ/16) (a^2*ε/4)
  have he : 0 < ε := by unfold ε; positivity
  have hsmall : ε < δ/2 := by unfold ε; nlinarith
  have hfar : 2*ε ≤ a*δ/4 := by unfold ε; nlinarith
  have hr : 0 < ρ := by unfold ρ; positivity
  have hdiam : 2*ρ < a*δ/4 := by
    have hi : ρ ≤ a*δ/16 := min_le_left _ _
    linarith only [hi, mul_pos ha hd]
  have hcurv : ρ*(2/ε) < a^2 := by
    have hi : ρ ≤ a^2*ε/4 := min_le_right _ _
    rw [← mul_div_assoc, div_lt_iff₀ he]
    linarith only [hi, mul_pos (sq_pos_of_pos ha) he]
  refine ⟨δ * (B/(a*δ/8)+1)^3 / ρ, by positivity, ρ, hr, ?_⟩
  intro n L γ hn hL h hbox
  let K : ℝ≥0 := ⟨2/ε, by positivity⟩
  have hl : LipschitzWith K (vel γ ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, Real.dist_eq]
    exact h.vel_lip he x y
  have hs := h.speed he (by linarith)
  obtain ⟨fp,vp⟩ := h.repeats ε
  refine ⟨avg γ ε,vel γ ε,fp,vp,h.derivative ε,⟨K,hl⟩,hs,avg_in_box h.cont he hbox,
    h.ambient hL ha ha' he hsmall hfar, ?_, ?_⟩
  · exact closed_tube hL fp vp (continuous_iff_continuousAt.mpr
      fun x => (h.derivative ε x).continuousAt) hl.continuous
      (fun hs ht => h.normal_injective ha he hsmall hfar hr hdiam hcurv hs ht)
  have hi := integral_mono_on hL.le (hl.continuous.norm.intervalIntegrable 0 L (μ := volume))
    (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => (hs x).2)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hi
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hi.trans (h.length_bound hL ha hd hB hn hbox)) hr.le

/-- The infimum over representatives, using the supremal open normal radius. -/
theorem rop_of_box {a δ B : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hd : 0 < δ) (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ {K : Set Space} {n L : ℝ} {γ : ℝ → Space},
      1 ≤ n → 0 < L → Isotopic K (range γ) → Cover γ L a δ →
      (∀ s i, γ s i ∈ Icc 0 (B*n^(1/3:ℝ))) → (ratios K).Nonempty ∧ Rop K ≤ C*n := by
  obtain ⟨C,hC,ρ,hr,construct⟩ := linear_of_box ha ha' hd hB
  refine ⟨C,hC,?_⟩
  intro K n L γ hn hL hk h hbox
  obtain ⟨f,v,fp,vp,hf,hl,hs,_,⟨H,ht,h₀,h₁⟩,tube,bound⟩ :=
    construct hn hL (h.control hL ha ha' hd) hbox
  have move : Isotopic (range γ) (range f) := by
    refine ⟨H,ht,h₀,?_⟩
    rw [← range_comp']
    simp only [h₁]
  have hreg (x : ℝ) : v x ≠ 0 := norm_pos_iff.mp (ha.trans_le (hs x).1)
  obtain ⟨ne,le⟩ := rop_le_of_closed_tube fp vp hL hf hl hreg (hk.trans move) hr tube
  exact ⟨ne,le.trans bound⟩

/-- A setwise conclusion suffices: neither an orientation of the output
nor an arclength parametrization has to be supplied to the theorem. -/
theorem box_of_secants {K J : Set Space} {p : Space} {a δ d : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hd : 0 < δ) (ht : Tame K) (iso : Isotopic K J)
    (hs : Secants J a δ) (inside : ∀ x ∈ J, dist x p ≤ d) :
    ∃ γ L, 0 < L ∧ Isotopic K (range γ) ∧ Cover γ L a (a*(δ/4)) ∧
      ∀ s i, γ s i ∈ Icc 0 (2*d) := by
  let q : Space := WithLp.toLp 2 (fun _ => d)
  let F : Motion := AffineIsometryEquiv.constVAdd ℝ Space (q-p)
  have eq (x : Space) : F x = x + (q-p) := add_comm _ _
  have move : Isotopic K (F '' J) := by
    rw [show ⇑F = fun x => x + (q-p) from funext eq]
    exact iso.trans (.translate J _)
  obtain ⟨γ,L,hL,hγ,h⟩ := (ht.move move).cover_of_secants (hs.rigid F) ha ha' hd
  refine ⟨γ,L,hL,hγ.symm ▸ move,h,?_⟩
  intro s i
  have mem : γ s ∈ F '' J := hγ ▸ mem_range_self s
  obtain ⟨x,hx,e⟩ := mem
  have h := (PiLp.dist_apply_le x p i).trans (inside x hx)
  rw [Real.dist_eq,abs_le] at h
  rw [← e,eq,mem_Icc]
  change 0 ≤ x i + (d - p i) ∧ x i + (d - p i) ≤ _
  constructor <;> linarith

/-- In particular, the infimum defining `Rop` is over a nonempty set for
*every* tame knot, independently of the uniform packing claim. -/
theorem Tame.ratios_nonempty {K : Set Space} (ht : Tame K) : (ratios K).Nonempty := by
  obtain ⟨D,iso,_⟩ := ht.minimal
  have small := (polygon_corners D.poly).eventually D.compact
  obtain ⟨r,hr,le,good⟩ := (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) |>.and
    (eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds zero_lt_one).and small))).exists
  obtain ⟨d,sub⟩ := D.compact.isBounded.subset_closedBall 0
  have pos : (0:ℝ) < max 1 d := zero_lt_one.trans_le (le_max_left _ _)
  have pr : 0 < r := hr
  obtain ⟨γ,L,hL,move,h,inside⟩ := box_of_secants pr le.le pr ht iso good (p := 0)
    (fun _ hx => (Metric.mem_closedBall.mp (sub hx)).trans (le_max_right 1 d))
  obtain ⟨_,_,bound⟩ := rop_of_box pr le.le (by positivity : 0 < r*(r/4))
    (by positivity : 0 < 2*max 1 d)
  refine (bound le_rfl hL move h ?_).1
  rw [Real.one_rpow,mul_one]; exact inside

/-- Both inductions use the same cut relation, including the labelled
source charts. Only the primitive leaves require an actual model. -/
theorem local_construction : LocalConstruction := by
  obtain ⟨d,hd,δ,small,all⟩ := Material.opening.theaters
  intro M _
  obtain ⟨b,hb,make⟩ := Theater.stock_of_peels hd small.2 ⌈7*M⌉₊
  refine ⟨32*b,by linarith,δ,small,?_⟩
  intro D hn
  obtain ⟨S,cuts,peel⟩ := all D hn
  exact ⟨S.atlas δ,cuts,(make peel).leaves hb,
    (S.atlas δ).joins_of_casts S.casts (by linarith [small.2]),S.start⟩

/-- The global metric conclusion of the packing argument. Every point sees
only one directed arc within distance δ, with no dependence on cut depth. -/
theorem packing : ∃ B > (0:ℝ), ∃ a ∈ Ioc (0:ℝ) 1, ∃ δ > (0:ℝ), ∀ D : Diagram, 0 < D.n →
    ∃ γ L, 0 < L ∧ Isotopic D.knot (range γ) ∧ Cover γ L a δ ∧
      ∀ s i, γ s i ∈ Icc 0 (B*(D.n:ℝ)^(1/3:ℝ)) := by
  obtain ⟨B,hB,r,⟨hr,hr'⟩,lay⟩ := tiled_of_local local_construction
  have pos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨2*B,by positivity,r,⟨hr,hr'⟩,r*(r/4),by positivity,?_⟩
  intro D hn
  obtain ⟨X,h,src,spot,hc,ho,inside,good⟩ := lay D hn
  obtain ⟨J,p,carry,hs,sub⟩ := Tile.carries src spot hc ho (by positivity) inside good
  have tame : Tame D.knot := ⟨D.poly,Isotopic.refl _⟩
  rw [mul_assoc]
  exact box_of_secants hr hr' hr tame carry.isotopic hs sub

/-- The same closed normal radius works for every regular diagram with
at least one crossing. No minimization of the diagram is needed here. -/
theorem thick_representatives : ∃ B > (0:ℝ), ∃ ρ > (0:ℝ), ∃ C > (0:ℝ),
    ∀ D : Diagram, 0 < D.n → ∃ (L : ℝ) (f v : ℝ → Space) (fp : Periodic f L) (vp : Periodic v L),
      0 < L ∧ Isotopic D.knot (range f) ∧ (∀ x, HasDerivAt f (v x) x) ∧
      (∃ k, LipschitzWith k v) ∧ (∀ x, v x ≠ 0) ∧
      (∀ s i, f s i ∈ Icc 0 (B*(D.n:ℝ)^(1/3:ℝ))) ∧
      IsClosedEmbedding (fun z : {z : AddCircle L × Space //
        ‖z.2‖ ≤ ρ ∧ ⟪vp.lift z.1,z.2⟫_ℝ = 0} => fp.lift z.val.1 + z.val.2) ∧
      (∫ s in (0:ℝ)..L, ‖v s‖) / ρ ≤ C*D.n := by
  obtain ⟨B,hB,a,⟨ha,unit⟩,δ,hd,pack⟩ := packing
  obtain ⟨C,hC,ρ,hr,construct⟩ := linear_of_box ha unit hd hB
  refine ⟨B,hB,ρ,hr,C,hC,?_⟩
  intro D hn
  obtain ⟨γ,L,hL,iso,h,inside⟩ := pack D hn
  obtain ⟨f,v,fp,vp,hf,hl,hs,box,⟨H,ht,h₀,h₁⟩,tube,bound⟩ :=
    construct (n := D.n) (by exact_mod_cast hn) hL (h.control hL ha unit hd) inside
  refine ⟨L,f,v,fp,vp,hL,iso.trans ⟨H,ht,h₀,?_⟩,hf,hl,
    fun x => norm_pos_iff.mp (ha.trans_le (hs x).1),box,tube,bound⟩
  rw [← range_comp']
  simp only [h₁]

theorem linear_bound : LinearBound := by
  obtain ⟨_,_,ρ,hr,C,hC,build⟩ := thick_representatives
  refine ⟨C,hC,?_⟩
  intro K ht hk
  obtain ⟨D,iso,minimal⟩ := ht.minimal
  have hn : 0 < D.n := minimal.symm ▸ cr_pos ht hk
  obtain ⟨L,f,v,fp,vp,hL,h,hf,hl,reg,_,tube,bound⟩ := build D hn
  rw [← minimal]
  exact (rop_le_of_closed_tube fp vp hL hf hl reg (iso.trans h) hr tube).2.trans bound

/-- Diao's question, with nontriviality expressed using a round unit circle. -/
theorem ropelength : ∃ C > (0:ℝ), ∀ K : Set Space, Tame K →
    (¬ ∃ d : Space, d ≠ 0 ∧ Isotopic K (round d)) → Rop K ≤ C * cr K :=
  round_statement.mp linear_bound

theorem no_superlinear : ¬ Superlinear := question_iff.mp linear_bound

#print axioms linear_of_box
#print axioms rop_of_box
#print axioms box_of_secants
#print axioms Tame.ratios_nonempty
#print axioms local_construction
#print axioms packing
#print axioms thick_representatives
#print axioms linear_bound
#print axioms ropelength
#print axioms no_superlinear

end Diao
end
