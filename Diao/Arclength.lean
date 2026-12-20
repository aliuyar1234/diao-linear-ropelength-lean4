module

public import Diao.Length
public import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
The packing argument can work with *sets*, before the arclength or even
the order of traversal of the final knot is known. A ball with a common
secant axis admits a one-dimensional injective projection. On any simple
arc in this ball the projection is strictly monotone in one of the two
directions. Its variation controls the arc's length.
-/

@[expose] public section

open Function Set Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section
namespace Diao

def Axis (K : Set Space) (a : ℝ) (e : Space) : Prop :=
  ‖e‖ = 1 ∧ ∀ y ∈ K, ∀ z ∈ K, a * dist y z ≤ |⟪e,y-z⟫_ℝ|

def Secants (K : Set Space) (a δ : ℝ) : Prop :=
  ∀ x ∈ K, ∃ e : Space, Axis (K ∩ ball x δ) a e

structure SimpleTrace (f : ℝ → Space) (P : ℝ) : Prop where
  pos : 0 < P
  cont : Continuous f
  period : Periodic f P
  simple : ∀ s t, s < t → t < s+P → f s ≠ f t

variable {f : ℝ → Space} {P a δ s t : ℝ} {K : Set Space} {e : Space}

theorem Axis.injective (ax : Axis K a e) (ha : 0 < a) : InjOn (fun y => ⟪e,y⟫_ℝ) K := by
  intro y hy z hz eq
  change ⟪e,y⟫_ℝ = ⟪e,z⟫_ℝ at eq
  have b := ax.2 y hy z hz
  rw [inner_sub_right,eq,sub_self,abs_zero] at b
  exact dist_le_zero.mp (nonpos_of_mul_nonpos_right b ha)

theorem SimpleTrace.injOn (h : SimpleTrace f P) (ht : t < s+P) : InjOn f (Icc s t) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (h.simple x y lt (by linarith only [hx.1,hy.2,ht]) he).elim
  · exact eq
  exact (h.simple y x gt (by linarith only [hy.1,hx.2,ht]) he.symm).elim

def Directed (f : ℝ → Space) (s t a : ℝ) (e : Space) : Prop :=
  ∀ u v, s ≤ u → u ≤ v → v ≤ t → a * dist (f v) (f u) ≤ ⟪e,f v - f u⟫_ℝ

theorem Axis.orient (ax : Axis K a e) (ha : 0 < a) (h : SimpleTrace f P)
    (hst : s ≤ t) (ht : t < s + P) (here : MapsTo f (Icc s t) K) :
    ∃ d, Axis K a d ∧ Directed f s t a d := by
  let g (x : ℝ) := ⟪e,f x⟫_ℝ
  have cg : Continuous g := continuous_const.inner h.cont
  have ig : InjOn g (Icc s t) := (ax.injective ha).comp (h.injOn ht) here
  rcases cg.continuousOn.strictMonoOn_of_injOn_Icc' hst ig with up|down
  · refine ⟨e,ax,fun u v hu huv hv => ?_⟩
    have us : u ∈ Icc s t := ⟨hu,huv.trans hv⟩
    have vs : v ∈ Icc s t := ⟨hu.trans huv,hv⟩
    have b := ax.2 _ (here vs) _ (here us)
    rwa [abs_of_nonneg (show 0 ≤ ⟪e,f v - f u⟫_ℝ by
      rw [inner_sub_right]; exact sub_nonneg.mpr (up.monotoneOn us vs huv))] at b
  have rev : Axis K a (-e) := by
    refine ⟨(norm_neg e).trans ax.1, fun y hy z hz => ?_⟩
    rw [inner_neg_left, abs_neg]
    exact ax.2 _ hy _ hz
  refine ⟨-e,rev,fun u v hu huv hv => ?_⟩
  have us : u ∈ Icc s t := ⟨hu,huv.trans hv⟩
  have vs : v ∈ Icc s t := ⟨hu.trans huv,hv⟩
  have b := rev.2 _ (here vs) _ (here us)
  rwa [abs_of_nonneg (show 0 ≤ ⟪-e,f v - f u⟫_ℝ by
    rw [inner_neg_left,inner_sub_right,neg_sub]
    exact sub_nonneg.mpr (down.antitoneOn us vs huv))] at b

theorem Directed.variation (dir : Directed f s t a e) (ha : 0 < a) (hst : s ≤ t) :
    eVariationOn f (Icc s t) ≤ ENNReal.ofReal (⟪e,f t - f s⟫_ℝ / a) := by
  let g (x : ℝ) := ⟪e,f x⟫_ℝ / a
  have est (u v : ℝ) (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) (huv : u ≤ v) :
      dist (f v) (f u) ≤ g v - g u := by
    unfold g
    rw [← sub_div, ← inner_sub_right, le_div_iff₀ ha, mul_comm]
    exact dir u v hu.1 huv hv.2
  have mono : MonotoneOn g (Icc s t) := fun u hu v hv huv =>
    sub_nonneg.mp (dist_nonneg.trans (est u v hu hv huv))
  have v := mono.eVariationOn_eq (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  rw [inter_self] at v
  rw [inner_sub_right, sub_div]
  change eVariationOn f (Icc s t) ≤ ENNReal.ofReal (g t - g s)
  rw [← v]
  apply iSup_le
  rintro ⟨n,u,hu,us⟩
  refine le_trans (Finset.sum_le_sum ?_) (eVariationOn.sum_le (f := g) (n := n) hu us)
  intro i _
  rw [edist_dist,edist_dist,Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal ((est _ _ (us _) (us _) (hu (Nat.le_succ i))).trans
    (le_abs_self _))

theorem Secants.locallyBounded (hs : Secants (range f) a δ) (ha : 0 < a) (hd : 0 < δ)
    (h : SimpleTrace f P) : LocallyBoundedVariationOn f univ := by
  intro u v _ _
  rw [univ_inter]
  rcases le_or_gt u v with huv|hvu
  case inr => simp [BoundedVariationOn, Icc_eq_empty_of_lt hvu]
  obtain ⟨η,hη,small⟩ := uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc u v) h.cont.continuousOn) δ hd
  let r := min η P / 2
  have hr : 0 < r := half_pos (lt_min hη h.pos)
  have localBound {x y : ℝ} (hx : u ≤ x) (hxy : x ≤ y) (hy : y ≤ v) (hl : y-x ≤ r) :
      BoundedVariationOn f (Icc x y) := by
    obtain ⟨e,ax⟩ := hs (f x) (mem_range_self _)
    have lt : y-x < min η P := by unfold r at *; linarith
    obtain ⟨leη,leP⟩ := lt_min_iff.mp lt
    obtain ⟨d,_,dir⟩ := ax.orient ha h hxy (by linarith) (by
      intro z hz
      refine ⟨mem_range_self z, small z ⟨hx.trans hz.1,hz.2.trans hy⟩
        x ⟨hx,hxy.trans hy⟩ ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
      linarith only [leη,hz.2])
    exact ((dir.variation ha hxy).trans_lt ENNReal.ofReal_lt_top).ne
  have bound (k : ℕ) : ∀ y, u ≤ y → y ≤ v → y-u ≤ k*r → BoundedVariationOn f (Icc u y) := by
    induction k with
    | zero =>
      intro y lo hi l
      exact localBound le_rfl lo hi (l.trans (by simp [hr.le]))
    | succ k ih =>
      intro y lo hi l
      rcases le_or_gt (y-u) r with ok|long
      · exact localBound le_rfl lo hi ok
      have hy : y-r ≤ y := sub_le_self _ hr.le
      have split := eVariationOn.Icc_add_Icc f (by linarith : u ≤ y-r) hy (mem_univ _)
      simp only [univ_inter] at split
      rw [BoundedVariationOn, ← split, ENNReal.add_ne_top]
      rw [Nat.cast_succ] at l
      exact ⟨ih _ (by linarith) (hy.trans hi) (by linarith),
        localBound (by linarith) hy hi (by linarith)⟩
  exact bound ⌈(v-u)/r⌉₊ v huv le_rfl ((div_le_iff₀ hr).mp (Nat.le_ceil _))

private lemma shift_surj {q : ℝ → ℝ} {L : ℝ} (hq : Continuous q) (hp : 0 < P) (hl : 0 < L)
    (add : ∀ x, q (x+P) = q x + L) : Surjective q := by
  have step (x : ℝ) (k : ℤ) : q (x+k • P) = q x + k • L := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_zsmul,one_zsmul,← add_assoc,add,ih,add_zsmul,one_zsmul,add_assoc]
    | pred n ih =>
      rw [sub_zsmul,one_zsmul,sub_zsmul,one_zsmul,← sub_eq_add_neg,← sub_eq_add_neg,
        ← add_sub_assoc,← add_sub_assoc]
      apply eq_sub_iff_add_eq.mpr
      rw [← add,sub_add_cancel,ih]
  intro y
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hl y (q 0)
  rw [← add, zero_add] at hk
  obtain ⟨x,_,eq⟩ := intermediate_value_Icc hp.le hq.continuousOn (Ico_subset_Icc_self hk)
  exact ⟨_,(step x k).trans (by rw [eq,sub_add_cancel])⟩

/-- Arclength on the whole lift, including intervals straddling the seam.
No finite total length on ℝ is assumed. -/
theorem SimpleTrace.arclength (h : SimpleTrace f P) (hv : LocallyBoundedVariationOn f univ) :
    ∃ (γ : ℝ → Space) (L : ℝ), SimpleTrace γ L ∧ range γ = range f ∧
      (∀ x y, ‖γ x - γ y‖ ≤ |x-y|) ∧ ∀ x y, variationOnFromTo γ univ x y = y-x := by
  let q := variationOnFromTo f univ 0
  have cq : Continuous q := continuousOn_univ.mp fun x hx =>
    (hv.continuousWithinAt_variationOnFromTo_iff (mem_univ 0) hx).mpr (h.cont.continuousOn x hx)
  have mono : StrictMono q := by
    intro x y hxy
    refine lt_of_le_of_ne (variationOnFromTo.monotoneOn hv (mem_univ _)
      (mem_univ _) (mem_univ _) hxy.le) ?_
    intro he
    obtain ⟨z,hxz,zy⟩ := exists_between (lt_min hxy (lt_add_of_pos_right x h.pos))
    exact h.simple _ _ hxz (lt_min_iff.mp zy).2
      (hv.eqOn_of_variationOnFromTo_eq (mem_univ _) (mem_univ _) (mem_univ _) he
        (show z ∈ univ ∩ Icc x y from ⟨mem_univ _,hxz.le,(lt_min_iff.mp zy).1.le⟩)).symm
  let L := q P
  have hL : 0 < L := (variationOnFromTo.self f univ (0:ℝ)).symm.trans_lt (mono h.pos)
  have step (x : ℝ) : q (x+P) = q x + L := by
    have eq : variationOnFromTo f univ x (x+P) = L := by
      unfold L q
      rw [variationOnFromTo.eq_of_le _ _ (le_add_of_nonneg_right h.pos.le),
        variationOnFromTo.eq_of_le _ _ h.pos.le,univ_inter,univ_inter,h.period.eVariationOn_Icc_add]
    rw [← eq]
    exact (variationOnFromTo.add hv (mem_univ _) (mem_univ _) (mem_univ _)).symm
  let Q := mono.orderIsoOfSurjective q (shift_surj cq h.pos hL step)
  let γ := f ∘ Q.symm
  have back (x : ℝ) : Q.symm (x+L) = Q.symm x + P := by
    apply Q.injective
    rw [Q.apply_symm_apply, show Q (Q.symm x + P) = Q (Q.symm x) + L from step _,
      Q.apply_symm_apply]
  have hg : SimpleTrace γ L := by
    refine ⟨hL,h.cont.comp Q.symm.continuous,fun x => ?_,fun s t st hi => ?_⟩
    · simp only [γ,comp_apply,back]; exact h.period _
    exact h.simple _ _ (Q.symm.strictMono st) ((Q.symm.strictMono hi).trans_eq (back _))
  refine ⟨γ,L,hg,Q.symm.surjective.range_comp f,fun x y => ?_,fun x y => ?_⟩
  · have le := hv.dist_le_abs_sub_variationOnFromTo (mem_univ 0)
      (mem_univ (Q.symm x)) (mem_univ (Q.symm y))
    change dist (γ x) (γ y) ≤ |Q (Q.symm x) - Q (Q.symm y)| at le
    rwa [dist_eq_norm,Q.apply_symm_apply,Q.apply_symm_apply] at le
  unfold γ
  rw [variationOnFromTo.comp_eq_of_monotoneOn f _ (Q.symm.monotone.monotoneOn univ)
    (mem_univ x) (mem_univ y),image_univ,Q.symm.surjective.range_eq,
    ← variationOnFromTo.sub_right hv (mem_univ 0) (mem_univ _) (mem_univ _)]
  exact congrArg₂ (· - ·) (Q.apply_symm_apply y) (Q.apply_symm_apply x)

#print axioms Secants.locallyBounded
#print axioms SimpleTrace.arclength

end Diao
end
