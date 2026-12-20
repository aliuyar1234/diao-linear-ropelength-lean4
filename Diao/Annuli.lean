module

public import Diao.Planar
public import TauCeti.Topology.Homeomorph.CompactQuotient
public import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.Homeomorph.Piecewise

/-!
Straightening a Jordan curve by an arbitrary plane homeomorphism would
not give a bound on displacement. Match two closed annuli with a common
outer parametrization instead, fill their hole, then use the identity
outside. This also handles a curve meeting the unit circle.
-/

public section

open Function Set Topology Metric TauCeti

noncomputable section
namespace Diao.Plane

variable {P : Type} [TopologicalSpace P] {A B D : Set ℂ}

theorem matchAnnuli (a : P ≃ₜ A) (b : P ≃ₜ B) :
    ∃ f : ℂ → ℂ, ContinuousOn f A ∧ BijOn f A B ∧ ∀ p, f (a p) = b p := by
  let F := a.symm.trans b
  let f := Function.extend Subtype.val (Subtype.val ∘ F) (id : ℂ → ℂ)
  have eval (x : A) : f x = F x := Subtype.val_injective.extend_apply _ _ x
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr ?_,⟨?_,?_,?_⟩,?_⟩
  · have e : A.domRestrict f = Subtype.val ∘ F := funext eval
    rw [e]; exact continuous_subtypeVal.comp F.continuous
  · intro x hx
    exact (eval ⟨x,hx⟩).symm ▸ (F ⟨x,hx⟩).property
  · intro x hx y hy h
    have e := (eval ⟨x,hx⟩).symm.trans (h.trans (eval ⟨y,hy⟩))
    exact congrArg Subtype.val (F.injective (Subtype.ext e))
  · intro y hy
    exact ⟨_,(F.symm ⟨y,hy⟩).property,(eval _).trans (congrArg Subtype.val (F.apply_symm_apply _))⟩
  intro p
  rw [eval,show F (a p) = b p from congrArg b (a.symm_apply_apply p)]

theorem fillAnnulus {r R : ℝ} (hr : r < R) (small : D ⊆ closedBall 0 R)
    {f : ℂ → ℂ} (cf : ContinuousOn f (closedBall 0 R \ ball 0 r))
    (bf : BijOn f (closedBall 0 R \ ball 0 r) (closedBall 0 R \ D))
    (fix : EqOn f id (sphere 0 R)) {E : ℂ → ℂ} (rim : EqOn E f (sphere 0 r))
    (ce : ContinuousOn E (closedBall 0 r)) (disk : BijOn E (ball 0 r) D) :
    ∃ H : ℂ ≃ₜ ℂ, EqOn H E (closedBall 0 r) ∧ EqOn H id (closedBall 0 R)ᶜ := by
  classical
  let g := (ball (0:ℂ) r).piecewise E f
  have first : EqOn g E (ball 0 r) := piecewise_eqOn _ _ _
  have second : EqOn g f (closedBall 0 R \ ball 0 r) :=
    (piecewise_eqOn_compl _ _ _).mono fun _ h => h.2
  have inner : EqOn g E (closedBall 0 r) := by
    intro x hx
    by_cases hx' : x ∈ ball (0:ℂ) r
    · exact first hx'
    have h : x ∈ sphere (0:ℂ) r := by rw [← closedBall_sdiff_ball]; exact ⟨hx,hx'⟩
    exact (second ⟨closedBall_subset_closedBall hr.le hx,hx'⟩).trans
      (rim h).symm
  have cover : ball (0:ℂ) r ∪ closedBall 0 R \ ball 0 r = closedBall 0 R :=
    union_sdiff_cancel (ball_subset_closedBall.trans (closedBall_subset_closedBall hr.le))
  have cg : ContinuousOn g (closedBall 0 R) := by
    refine ((ce.congr inner).union_of_isClosed (cf.congr second)
      isClosed_closedBall (isClosed_closedBall.sdiff isOpen_ball)).mono ?_
    exact cover.symm.subset.trans (union_subset_union_left _ ball_subset_closedBall)
  have bg : BijOn g (closedBall 0 R) (closedBall 0 R) := by
    have left := disk.congr first.symm
    have right := bf.congr second.symm
    have both := left.union right ((injOn_union disjoint_sdiff_right).mpr
      ⟨left.injOn,right.injOn,fun x hx y hy e => (right.mapsTo hy).2 (e ▸ left.mapsTo hx)⟩)
    rwa [cover,union_sdiff_cancel small] at both
  have outer : EqOn g id (sphere 0 R) := by
    intro z hz
    exact (second ⟨sphere_subset_closedBall hz,fun h =>
      (mem_ball.mp h).not_ge (hr.le.trans (mem_sphere.mp hz).ge)⟩).trans (fix hz)
  obtain ⟨H,inBall,outside⟩ := exists_homeomorph_of_bijOn_closedBall_compl cg bg
    continuousOn_id (bijOn_id _) outer Filter.tendsto_id
  exact ⟨H,(inBall.mono (closedBall_subset_closedBall hr.le)).trans inner,outside⟩

end Diao.Plane
end
