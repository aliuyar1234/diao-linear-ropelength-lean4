module

public import Diao.Spin
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.Conformal.Jordan.Annulus
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
Local version of the planar annulus construction. A germ of a plane
embedding at zero can be matched, up to a linear isometry on the input,
by a homeomorphism supported inside any given disk about zero.
-/

@[expose] public section

open TauCeti Set Function Metric Topology Filter

noncomputable section
namespace Diao.Plane

variable {f : ℂ → ℂ} {r R : ℝ}

theorem image_ball (hr : 0 < r) (cf : ContinuousOn f (closedBall 0 r))
    (hf : InjOn f (closedBall 0 r)) :
    f '' ball 0 r = filledHull (f '' sphere 0 r) \ (f '' sphere 0 r) := by
  let A := f '' closedBall 0 r
  have ha : IsCompact A := (isCompact_closedBall _ _).image_of_continuousOn cf
  let h := (isCompact_closedBall _ _).imageHomeomorph cf hf
  have inside (z : ℂ) (hz : z ∈ closedBall 0 r) : f z ∈ interior A ↔ z ∈ ball 0 r := by
    have e := h.coe_apply_mem_interior_iff (E := ℂ) (F := ℂ) rfl ⟨z,hz⟩
    simpa only [interior_closedBall _ hr.ne',h,IsCompact.imageHomeomorph_apply] using e
  have int : f '' ball 0 r = interior A := by
    refine subset_antisymm (image_subset_iff.mpr (fun x hx =>
      (inside x (ball_subset_closedBall hx)).mpr hx)) ?_
    intro x hx
    obtain ⟨z,hz,rfl⟩ := (show x ∈ A from interior_subset hx)
    exact ⟨z,(inside z hz).mp hx,rfl⟩
  have bd : f '' sphere 0 r = frontier A := by
    rw [← closedBall_sdiff_ball,hf.image_sdiff,inter_eq_self_of_subset_right ball_subset_closedBall,
      int,frontier,ha.isClosed.closure_eq]
  have jordan := (isJordanCurve_sphere 0 hr).image (cf.mono sphere_subset_closedBall)
    (hf.mono sphere_subset_closedBall)
  rw [bd] at jordan
  have ne : (interior A).Nonempty := int ▸ (nonempty_ball.mpr hr).image _
  rw [int,bd,jordan.filledHull_frontier_eq ha ne,frontier,ha.isClosed.closure_eq]
  exact (sdiff_sdiff_cancel_left interior_subset).symm

private theorem supported_disk (hr : 0 < r) (hrR : r < R)
    (cf : ContinuousOn f (closedBall 0 r)) (hf : InjOn f (closedBall 0 r))
    (small : f '' sphere 0 r ⊆ ball 0 R) :
    ∃ (H : ℂ ≃ₜ ℂ) (L : Spin), EqOn H (f ∘ L) (closedBall 0 r) ∧
      EqOn H id (closedBall 0 R)ᶜ := by
  have big := hr.trans hrR
  have cs := cf.mono (sphere_subset_closedBall (x := 0) (ε := r))
  have inj := hf.mono sphere_subset_closedBall
  have j := (isJordanCurve_sphere 0 hr).image cs inj
  let φ := (sphereCircleHomeomorph 0 one_pos).trans (sphereCircleHomeomorph 0 big).symm
  have inner : filledHull (sphere (0:ℂ) R) \ sphere 0 R = ball 0 R := by
    rw [filledHull_sphere _ big.le,closedBall_sdiff_sphere]
  obtain ⟨a,af,ai⟩ := exists_homeomorph_sphere_prod_unitInterval_of_homeomorph
    (isJordanCurve_sphere 0 hr)
    ((sphere_subset_closedBall.trans (closedBall_subset_ball hrR)).trans inner.symm.subset) φ
  obtain ⟨b,bf,bi⟩ := exists_homeomorph_sphere_prod_unitInterval_of_homeomorph
    j (small.trans inner.symm.subset) φ
  let ψ := (isCompact_sphere 0 r).imageHomeomorph cs inj
  obtain ⟨g,L,cg,hg,act,rim⟩ := turnAnnuli hr a b (fun u => (af u).trans (bf u).symm) ai bi
    ψ (f := f) (by simp [ψ])
  rw [filledHull_sphere _ big.le,filledHull_sphere _ hr.le,closedBall_sdiff_sphere] at cg hg
  have fix : EqOn g id (sphere 0 R) := by
    intro z hz
    obtain ⟨u,hu⟩ := φ.surjective ⟨z,hz⟩
    have e := act u
    rwa [af,hu] at e
  have fits := (sdiff_subset (s := filledHull _) (t := f '' sphere 0 r)).trans
    ((j.isCompact.filledHull_subset_ball small).trans ball_subset_closedBall)
  have c : ContinuousOn (f ∘ L) (closedBall 0 r) := cf.comp L.continuous.continuousOn
    (fun _ h => by rwa [mem_closedBall_zero_iff,L.norm_map,← mem_closedBall_zero_iff])
  have d : BijOn L (ball 0 r) (ball 0 r) := by
    simpa only [L.image_ball,map_zero] using L.injective.bijOn_image (s := ball 0 r)
  have disk := ((hf.mono ball_subset_closedBall).bijOn_image).comp d
  rw [image_ball hr cf hf] at disk
  obtain ⟨H,ih,oh⟩ := fillAnnulus hrR fits cg hg fix rim c disk
  exact ⟨H,L,ih,oh⟩

theorem supported_germ {U : Set ℂ} (hu : U ∈ 𝓝 (0:ℂ)) (cf : ContinuousOn f U)
    (hf : InjOn f U) (zero : f 0 = 0) (hR : 0 < R) :
    ∃ (H : ℂ ≃ₜ ℂ) (L : Spin), EqOn H id (closedBall 0 R)ᶜ ∧
      ∀ᶠ z in 𝓝 (0:ℂ), H z = f (L z) := by
  have dest : ball (0:ℂ) R ∈ 𝓝 (f 0) := zero.symm ▸ ball_mem_nhds _ hR
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hu
    ((cf.continuousAt hu) dest))
  let s := min r (R/2)
  have lt : s < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have pos : 0 < s := lt_min hr (half_pos hR)
  have incl := (closedBall_subset_closedBall (min_le_left r (R/2))).trans sub
  have inside := incl.trans inter_subset_left
  obtain ⟨H,L,eq,fix⟩ := supported_disk pos lt (cf.mono inside) (hf.mono inside)
    (image_subset_iff.mpr (sphere_subset_closedBall.trans (incl.trans inter_subset_right)))
  exact ⟨H,L,fix,eventually_of_mem (closedBall_mem_nhds _ pos) (fun _ h => eq h)⟩

#print axioms image_ball
#print axioms supported_germ

end Diao.Plane
end
