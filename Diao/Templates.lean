module

public import Diao.Tracks

/-!
The base case may use a finite catalogue of *unscaled* polygonal templates.
No a priori bound on their angles, aspect ratios of individual facets or
number of linear segments is needed. Endpoints are allowed.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped InnerProductSpace

noncomputable section
namespace Diao

def leg (x u : Space) := (fun t : ℝ => x + t • u) '' Ici 0

def Corners (K : Set Space) : Prop :=
  ∀ x ∈ K, ∃ r > (0:ℝ), ∃ u v : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u ≠ v ∧
    K ∩ ball x r ⊆ leg x u ∪ leg x v

private lemma same_leg {x u e : Space} {a : ℝ} (hu : ‖u‖ = 1) (he : |⟪e,u⟫_ℝ| = a) :
    ∀ y ∈ leg x u, ∀ z ∈ leg x u, a * dist y z ≤ |⟪e,y-z⟫_ℝ| := by
  rintro _ ⟨t,_,rfl⟩ _ ⟨s,_,rfl⟩
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,hu,mul_one,Real.norm_eq_abs,
    inner_smul_right,abs_mul,he,mul_comm]

private lemma across {x u v e : Space} {a : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ha : 0 < a) (h₁ : ⟪e,u⟫_ℝ = a) (h₂ : ⟪e,v⟫_ℝ = -a) :
    ∀ y ∈ leg x u, ∀ z ∈ leg x v, a * dist y z ≤ |⟪e,y-z⟫_ℝ| := by
  rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩
  rw [dist_eq_norm,add_sub_add_left_eq_sub,inner_sub_right,inner_smul_right,inner_smul_right,h₁,h₂]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ha.le).trans ?_
  rw [norm_smul_of_nonneg ht,norm_smul_of_nonneg hs,hu,hv]
  exact le_trans (by linarith) (le_abs_self _)

lemma axis_corner (x : Space) {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ne : u ≠ v) :
    ∃ a > (0:ℝ), ∃ e, Axis (leg x u ∪ leg x v) a e := by
  let a := ‖u-v‖/2
  let e := ‖u-v‖⁻¹ • (u-v)
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have pa : 0 < a := half_pos pos
  have sq := norm_sub_sq_real u v
  rw [hu,hv] at sq
  have up : ⟪e,u⟫_ℝ = a := by
    unfold e a
    rw [real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,hu,
      real_inner_comm u v,inv_mul_eq_div,div_eq_iff pos.ne']
    linarith
  have down : ⟪e,v⟫_ℝ = -a := by
    unfold e a
    rw [real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,hv,
      inv_mul_eq_div,div_eq_iff pos.ne']
    linarith
  refine ⟨a,pa,e,?_,?_⟩
  · unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ pos.ne']
  rintro y (hy|hy) z (hz|hz)
  · exact same_leg hu (by rw [up,abs_of_pos pa]) y hy z hz
  · exact across hu hv pa up down y hy z hz
  · rw [dist_comm,← neg_sub z y,inner_neg_right,abs_neg]
    exact across hu hv pa up down z hz y hy
  exact same_leg hv (by rw [down,abs_neg,abs_of_pos pa]) y hy z hz

variable {K : Set Space}

/-- A single small constant can be used both as the secant factor and
as the radius, and for all rigid motions of the template. -/
theorem Corners.eventually (h : Corners K) (hc : IsCompact K) :
    ∀ᶠ t : ℝ in 𝓝 0, Secants K t t := by
  have each (x : K) : ∃ r > (0:ℝ), ∃ a > (0:ℝ), ∃ e, Axis (K ∩ ball (x:Space) r) a e := by
    obtain ⟨r,hr,u,v,hu,hv,ne,sub⟩ := h x x.property
    obtain ⟨a,ha,e,ax⟩ := axis_corner x hu hv ne
    exact ⟨r,hr,a,ha,e,ax.mono sub le_rfl⟩
  choose r hr a ha e ax using each
  have cover : K ⊆ ⋃ x : K, ball (x:Space) (r x / 2) := by
    intro x hx
    exact mem_iUnion_of_mem (⟨x,hx⟩ : K) (mem_ball_self (half_pos (hr _)))
  obtain ⟨s,sub⟩ := hc.elim_finite_subcover _ (fun _ => isOpen_ball) cover
  have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ s, t < a x ∧ t < r x / 2 := by
    exact (eventually_all_finite s.finite_toSet).mpr fun x _ =>
      (eventually_lt_nhds (ha x)).and (eventually_lt_nhds (half_pos (hr x)))
  filter_upwards [small] with t ht
  intro y hy
  obtain ⟨x,hx,near⟩ := mem_iUnion₂.mp (sub hy)
  obtain ⟨le,lt⟩ := ht x hx
  refine ⟨e x,(ax x).mono (inter_subset_inter_right _ ?_) le.le⟩
  intro z hz
  exact mem_ball.mpr (by linarith only [dist_triangle z y x,mem_ball.mp hz,lt,mem_ball.mp near])

theorem uniform_templates {ι : Type*} [Finite ι] {K : ι → Set Space}
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, Corners (K i)) :
    ∃ t > (0:ℝ), t ≤ 1/130 ∧ ∀ i (F : Space ≃ᵃⁱ[ℝ] Space), Secants (F '' K i) t t := by
  have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, Secants (K i) t t :=
    eventually_all.mpr fun i => (hp i).eventually (hc i)
  obtain ⟨t,pos,bound,good⟩ := (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) |>.and
    (eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1/130)).and small))).exists
  exact ⟨t,pos,bound.le,fun i F => (good i).rigid F⟩

private def direction (x y : Space) := ‖y-x‖⁻¹ • (y-x)

private lemma unit_dir (x y : Space) (ne : y ≠ x) : ‖direction x y‖ = 1 := by
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ pos.ne']

private lemma segment_leg (x y : Space) (ne : y ≠ x) : affineSegment ℝ x y ⊆ leg x (direction x y) := by
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨t*‖y-x‖,mul_nonneg ht.1 pos.le,?_⟩
  dsimp only
  rw [direction,smul_smul,mul_assoc,mul_inv_cancel₀ pos.ne',mul_one,AffineMap.lineMap_apply,
    vsub_eq_sub,vadd_eq_add,add_comm]

private lemma overlap {x y : Space} {r : ℝ} (hr : 0 < r) (le : r ≤ ‖y-x‖) :
    x + r • direction x y ∈ affineSegment ℝ x y := by
  refine ⟨r/‖y-x‖,⟨by positivity,(div_le_one (hr.trans_le le)).mpr le⟩,?_⟩
  rw [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,div_eq_mul_inv,direction,smul_smul,add_comm]

theorem polygon_corners (p : Polygonal) : Corners (p.toPolygon.boundary ℝ) := by
  intro x hx
  obtain ⟨u,v,hu,hv,meet,U,hU,eq⟩ := p.isSimple.exists_mem_nhds_inter_boundary_eq hx
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r,hr,direction x u,direction x v,unit_dir x u hu,unit_dir x v hv,?_,?_⟩
  · intro same
    let t := min ‖u-x‖ ‖v-x‖
    have ht : 0 < t := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hu))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hv))
    have h : x + t • direction x u ∈ affineSegment ℝ x u ∩ affineSegment ℝ x v :=
      ⟨overlap ht (min_le_left _ _),by rw [same]; exact overlap ht (min_le_right _ _)⟩
    rw [meet,mem_singleton_iff,add_eq_left,smul_eq_zero] at h
    exact (norm_ne_zero_iff.mp (by rw [unit_dir x u hu]; norm_num)) (h.resolve_left ht.ne')
  rintro y ⟨hy,ny⟩
  have here : y ∈ U ∩ p.toPolygon.boundary ℝ := ⟨sub ny,hy⟩
  rw [eq] at here
  exact union_subset_union (segment_leg x u hu) (segment_leg x v hv) here.2

#print axioms axis_corner
#print axioms uniform_templates
#print axioms polygon_corners

end Diao
end
