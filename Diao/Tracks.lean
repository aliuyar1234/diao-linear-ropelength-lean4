module

public import Diao.Seams
public import Diao.Folds

/-!
These are estimates in the actual ambient Euclidean space. The transverse
coordinates on a straight product are measured in the (smaller) max norm.
The bent product is the restriction of a homeomorphism on all of space,
even when the cross-section is not convex or not connected.
-/

@[expose] public section

open Set Metric Function Topology
open scoped InnerProductSpace

noncomputable section
namespace Diao

variable {K : Set Space} {a δ : ℝ}

theorem Secants.rigid (h : Secants K a δ) (F : Space ≃ᵃⁱ[ℝ] Space) :
    Secants (F '' K) a δ := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨e,unit,ax⟩ := h x hx
  refine ⟨F.linearIsometryEquiv e,by rwa [LinearIsometryEquiv.norm_map],?_⟩
  rintro _ ⟨⟨y,hy,rfl⟩,ny⟩ _ ⟨⟨z,hz,rfl⟩,nz⟩
  rw [mem_ball,F.dist_map] at ny nz
  have sub : F y - F z = F.linearIsometryEquiv (y-z) := (F.map_vsub y z).symm
  rw [sub,F.linearIsometryEquiv.inner_map_map,F.dist_map]
  exact ax y ⟨hy,ny⟩ z ⟨hz,nz⟩

def atLevel (p : ℝ × ℝ) (t : ℝ) : Space := !₂[p.1,p.2,t]

lemma level_lower (p q : ℝ × ℝ) (s t : ℝ) :
    max (dist p q) |s-t| ≤ dist (atLevel p s) (atLevel q t) := by
  rw [Prod.dist_eq, ← Real.dist_eq]
  have le := PiLp.dist_apply_le (atLevel p s) (atLevel q t)
  exact max_le (max_le (le 0) (le 1)) (le 2)

private lemma level_upper {p q : ℝ × ℝ} {s t : ℝ} (h : dist p q ≤ 64*|s-t|) :
    dist (atLevel p s) (atLevel q t) ≤ 100*|s-t| := by
  rw [Prod.dist_eq, max_le_iff] at h
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  change dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 + dist s t ^ 2 ≤ _
  rw [Real.dist_eq s t]
  linarith only [sq_le_sq₀ dist_nonneg (by positivity) |>.mpr h.1,
    sq_le_sq₀ dist_nonneg (by positivity) |>.mpr h.2, sq_nonneg |s-t|]

variable {ι : Type*}

def prism (T : Set ℝ) (p : ℝ → ι → ℝ × ℝ) : Set Space :=
  ⋃ i, (fun t => atLevel (p t i) t) '' T

/-- Changing the number of tracks, duration and stage count does not
affect the two constants. The only spacing input is at equal levels. -/
theorem prism_secants {T : Set ℝ} {p : ℝ → ι → ℝ × ℝ}
    (speed : ∀ s ∈ T, ∀ t ∈ T, ∀ i, dist (p s i) (p t i) ≤ 64*|s-t|)
    (sep : ∀ t ∈ T, ∀ i j, i ≠ j → 1/2 ≤ dist (p t i) (p t j)) :
    Secants (prism T p) (1/100) (1/130) := by
  apply Secants.family
  · intro i _ _
    refine ⟨EuclideanSpace.single 2 1,?_,?_⟩
    · simp [EuclideanSpace.single,PiLp.norm_single]
    rintro _ ⟨⟨s,hs,rfl⟩,_⟩ _ ⟨⟨t,ht,rfl⟩,_⟩
    rw [EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial,one_mul]
    change 1/100 * dist (atLevel (p s i) s) (atLevel (p t i) t) ≤ |s-t|
    linarith only [level_upper (speed s hs t ht i)]
  rintro i j ne _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  have vel := speed t ht s hs j
  rw [abs_sub_comm] at vel
  have b := spatial_gap (p := fun u => p u i) (q := fun u => p u j)
    (s := s) (t := t) (by norm_num : (0:ℝ) ≤ 64) (sep s hs i j ne) vel
  exact le_trans (by norm_num : (1:ℝ)/130 ≤ (1/2)/(1+64)) (b.trans (level_lower _ _ _ _))

def bend (p : ℝ × ℝ) (r : ℝ) : Space := !₂[(turn p.2 r).1,p.1,(turn p.2 r).2]

def miter : ((ℝ × ℝ) × ℝ) ≃ₜ Space where
  toFun x := bend x.1 x.2
  invFun x := ((x 1,min (x 0) (x 2)),x 2 - x 0)
  left_inv x := Prod.ext (Prod.ext rfl (turn_inverse x.1.2 x.2).1) (turn_inverse x.1.2 x.2).2
  right_inv x := by
    ext i
    fin_cases i <;> simp [bend,turn] <;>
      rcases le_total (x 0) (x 2) with h|h <;> simp [h]
  continuous_toFun := by
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [turn] <;> fun_prop
  continuous_invFun := by fun_prop

lemma bend_lower (p q : ℝ × ℝ) (s t : ℝ) : dist p q ≤ dist (bend p s) (bend q t) := by
  rw [Prod.dist_eq,Real.dist_eq p.2]
  have le := PiLp.dist_apply_le (bend p s) (bend q t)
  refine max_le (le 1) ((turn_separation _ _ s t).trans (max_le ?_ ?_))
  · rw [← Real.dist_eq]; exact le 0
  rw [← Real.dist_eq]; exact le 2

private lemma bend_upper (p : ℝ × ℝ) (s t : ℝ) :
    dist (bend p s) (bend p t) ≤ |s-t| := by
  apply (sq_le_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  change dist (p.2 + max 0 (-s)) (p.2 + max 0 (-t)) ^ 2 + dist p.1 p.1 ^ 2 +
    dist (p.2 + max 0 s) (p.2 + max 0 t) ^ 2 ≤ _
  simp only [dist_self,Real.dist_eq,add_sub_add_left_eq_sub,sq_abs]
  have h (s : ℝ) : max 0 s - max 0 (-s) = s := by
    rcases le_total s 0 with h|h
    · simp [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]
    simp [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
  have sign : (max 0 s - max 0 t) * (max 0 (-s) - max 0 (-t)) ≤ 0 := by
    rcases le_total s t with le|le
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (max_le_max le_rfl le))
        (sub_nonneg.mpr (max_le_max le_rfl (neg_le_neg le)))
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (max_le_max le_rfl le))
      (sub_nonpos.mpr (max_le_max le_rfl (neg_le_neg le)))
  have eq := congrArg (fun u : ℝ => u^2) (congrArg₂ (· - ·) (h s) (h t))
  linarith only [sign,eq]

private lemma bend_axis (p : ℝ × ℝ) : Axis (range (bend p)) (1/2) !₂[-(√2/2),0,√2/2] := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ge : 1 ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg 2)]
    linarith
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  have inn : ⟪(!₂[-(√2/2),0,√2/2] : Space),bend p s - bend p t⟫_ℝ = √2/2*(s-t) := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    simp [bend]
    linear_combination √2/2 * (turn_inverse p.2 s).2 - √2/2 * (turn_inverse p.2 t).2
  rw [inn,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ √2/2)]
  exact mul_le_mul (by linarith) (bend_upper p s t) dist_nonneg (by positivity)

/-- Different labels may have different cut planes and arm lengths. -/
theorem miter_secants {p : ι → ℝ × ℝ} (T : ι → Set ℝ)
    (sep : ∀ i j, i ≠ j → δ ≤ dist (p i) (p j)) :
    Secants (⋃ i, bend (p i) '' T i) (1/2) δ := by
  apply Secants.family
  · intro i _ _
    exact ⟨_,(bend_axis (p i)).mono (inter_subset_left.trans (image_subset_range _ _)) le_rfl⟩
  rintro i j ne _ ⟨s,_,rfl⟩ _ ⟨t,_,rfl⟩
  exact (sep i j ne).trans (bend_lower _ _ s t)

#print axioms Secants.rigid
#print axioms prism_secants
#print axioms miter
#print axioms miter_secants

end Diao
end
