module

public import Diao.Annuli
public import Diao.Question
import TauCeti.Analysis.Complex.Conformal.Jordan.Annulus
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Topology.Homeomorph.SetCongr

/-!
Identify the excluded knot type using a round unit circle. Both the
annular and the disk versions of planar Schoenflies are used with
prescribed boundary values.
-/

public section

open Set Metric TauCeti

noncomputable section
namespace Diao

theorem Plane.straighten {J : Set ℂ} (hJ : IsJordanCurve J) :
    ∃ H : ℂ ≃ₜ ℂ, H '' sphere 0 1 = J ∧ ∃ C, ∀ z, ‖H z - z‖ ≤ C := by
  obtain ⟨r,sub⟩ := hJ.isCompact.isBounded.subset_ball 0
  let R := max r 2
  have big : 1 < R := lt_of_lt_of_le (by norm_num) (le_max_right r 2)
  have hr : 0 < R := zero_lt_one.trans big
  have small : J ⊆ ball 0 R := sub.trans (ball_subset_ball (le_max_left _ _))
  let φ := (sphereCircleHomeomorph 0 one_pos).trans (sphereCircleHomeomorph 0 hr).symm
  have inner : filledHull (sphere (0:ℂ) R) \ sphere 0 R = ball 0 R := by
    rw [filledHull_sphere _ hr.le,closedBall_sdiff_sphere]
  obtain ⟨a,af,ai⟩ := exists_homeomorph_sphere_prod_unitInterval_of_homeomorph
    (isJordanCurve_sphere 0 one_pos)
    ((sphere_subset_closedBall.trans (closedBall_subset_ball big)).trans inner.symm.subset) φ
  obtain ⟨b,bf,bi⟩ := exists_homeomorph_sphere_prod_unitInterval_of_homeomorph
    hJ (small.trans inner.symm.subset) φ
  obtain ⟨f,cf,hf,matchAB⟩ := matchAnnuli a b
  rw [filledHull_sphere _ hr.le,filledHull_sphere _ zero_le_one,closedBall_sdiff_sphere] at cf hf
  have fix : EqOn f id (sphere 0 R) := by
    intro z hz
    obtain ⟨u,hu⟩ := φ.surjective ⟨z,hz⟩
    have e := matchAB (u,0)
    rwa [af,bf,hu] at e
  have img : f '' sphere 0 1 = J := by
    rw [← ai,image_image,← bi]
    exact image_congr fun p _ => matchAB p
  have rim : sphere (0:ℂ) 1 ⊆ closedBall 0 R \ ball 0 1 := by
    rw [← closedBall_sdiff_ball]
    exact sdiff_subset_sdiff_left (closedBall_subset_closedBall big.le)
  let ψ := (isCompact_sphere (0:ℂ) 1).imageHomeomorph (cf.mono rim) (hf.injOn.mono rim)
  obtain ⟨E,agree,onto,disk,_⟩ := (ψ.trans (Homeomorph.setCongr img)).exists_homeomorph_sphere_eq
  have eq : EqOn E f (sphere 0 1) := by
    intro z hz
    have h := agree ⟨z,hz⟩
    simpa [ψ,Homeomorph.trans_apply,Homeomorph.setCongr_apply] using h
  have fits := (sdiff_subset (s := filledHull J) (t := J)).trans
    ((hJ.isCompact.filledHull_subset_ball small).trans ball_subset_closedBall)
  obtain ⟨H,send,outside⟩ := fillAnnulus big fits cf hf fix eq E.continuous.continuousOn
    (by rw [← disk]; exact E.injective.bijOn_image)
  obtain ⟨C,hC⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn
    (H.continuous.sub continuous_id).continuousOn
  refine ⟨H,(send.mono sphere_subset_closedBall).image_eq.trans onto,max 0 C,fun z => ?_⟩
  by_cases hz : z ∈ closedBall (0:ℂ) R
  · exact (hC z hz).trans (le_max_right _ _)
  simp [outside hz]

theorem Tame.knotted_iff {K : Set Space} (ht : Tame K) :
    Knotted K ↔ ¬ ∃ d : Space, d ≠ 0 ∧ Isotopic K (round d) := by
  constructor
  · rintro hk ⟨d,hd,h⟩
    exact hk ⟨_,d,h,hd,fun _ hx => hx.1⟩
  rintro h ⟨J,d,move,hd,flat⟩
  obtain ⟨hj,eq⟩ := Plane.shadow hd (ht.move move).jordan flat
  obtain ⟨H,circle,C,hC⟩ := Plane.straighten hj
  have iso := Plane.lift hd H hC (sphere 0 1)
  rw [Plane.circle,circle,eq] at iso
  exact h ⟨d,hd,move.trans iso.symm⟩

theorem round_statement : LinearBound ↔
    ∃ C > (0:ℝ), ∀ K : Set Space, Tame K → (¬ ∃ d : Space, d ≠ 0 ∧ Isotopic K (round d)) →
      Rop K ≤ C * cr K := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,fun K t k => h K t (t.knotted_iff.mpr k)⟩
  rintro ⟨C,hC,h⟩
  exact ⟨C,hC,fun K t k => h K t (t.knotted_iff.mp k)⟩

#print axioms Plane.straighten
#print axioms Tame.knotted_iff
#print axioms round_statement

end Diao
end
