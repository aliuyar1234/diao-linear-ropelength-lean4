module

public import Diao.Germ
public import Diao.Spherical
import TauCeti.Topology.Homeomorph.Extend
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
Match an open patch in a labelled disk to the Euclidean coordinates of
the original projection. Change the disk only within that patch. The
normal coordinate in the rigid motion is signed distance, even when
the original direction vector is not a unit vector.
-/

@[expose] public section

open Function Set Topology Metric Filter
open scoped InnerProductSpace

noncomputable section
namespace Diao.Diagram

open Plane (read write Spin)
open Surgery (Sphere)

variable (D : Diagram)

def sky (z : ℂ) := D.upper (write D.nonzero z)

lemma sky_read (x : Space) : D.sky (read D.nonzero x) = D.upper x := by
  rw [sky,Plane.write_read,D.upper_foot]

theorem sky_open : IsOpenEmbedding D.sky := by
  refine (D.continuous_upper.comp (Plane.continuous_write D.nonzero)).isOpenEmbedding_of_injective
    (E := ℂ) (F := Surgery.Plane) ?_ (by simp [Surgery.Plane])
  intro x y e
  have k := D.upper_iff.mp e
  have h := congrArg (fun z => read D.nonzero z) k
  have flat (z) : foot D.d (write D.nonzero z) = write D.nonzero z := by
    rw [foot,height,Plane.flat,zero_div,zero_smul,sub_zero]
  rwa [flat,flat,Plane.read_write,Plane.read_write] at h

theorem adjust {U : Set ℂ} (hu : IsOpen U) {e : ℂ → Sphere} (ce : ContinuousOn e U)
    (ie : InjOn e U) {p : ℂ} (hp : p ∈ U) (off : e p ≠ D.pole) :
    ∃ (T : Sphere ≃ₜ Sphere) (L : Spin) (c : ℂ), EqOn T id (e '' U)ᶜ ∧
      ∀ᶠ z in 𝓝 (0:ℂ), p + L z ∈ U ∧ T (e (p + L z)) = D.sky (c+z) := by
  obtain ⟨x,eq⟩ := D.upper_range.symm.subset off
  let c := read D.nonzero x
  let k (z : ℂ) := D.sky (c+z)
  have openK : IsOpenEmbedding k := D.sky_open.comp (Homeomorph.addLeft c).isOpenEmbedding
  have mid : k 0 = e p := by rw [show k 0 = D.sky (c+0) from rfl,add_zero,sky_read,eq]
  have ov := hu.image_of_continuousOn_of_injOn (E := ℂ) (F := Surgery.Plane) ce ie
    (by simp [Surgery.Plane])
  obtain ⟨R,hR,sub⟩ := nhds_basis_closedBall.mem_iff.mp (openK.continuous.continuousAt
    (ov.mem_nhds (show k 0 ∈ e '' U from ⟨_,hp,mid.symm⟩)))
  let v (z : ℂ) := p+z
  have cv : Continuous v := continuous_const.add continuous_id
  let W := v ⁻¹' (U ∩ e ⁻¹' range k)
  have hW : W ∈ 𝓝 (0:ℂ) := by
    apply cv.continuousAt
    rw [show v 0 = p from add_zero p]
    exact inter_mem (hu.mem_nhds hp) ((ce.continuousAt (hu.mem_nhds hp))
      (openK.isOpen_range.mem_nhds ⟨_,mid⟩))
  let f := invFun k ∘ e ∘ v
  have rel (z) (hz : z ∈ W) : k (f z) = e (v z) := invFun_eq hz.2
  have cf : ContinuousOn f W := openK.toIsInducing.continuousOn_iff.mpr
    ((ce.comp (s := W) cv.continuousOn (fun _ h => h.1)).congr (fun z h => rel z h))
  have inj : InjOn f W := by
    intro z hz w hw h
    exact add_left_cancel (ie hz.1 hw.1 ((rel _ hz).symm.trans ((congrArg k h).trans (rel _ hw))))
  have zero : f 0 = 0 := by
    apply openK.injective
    rw [rel _ (mem_of_mem_nhds hW),mid,show v 0 = p from add_zero p]
  obtain ⟨H,L,fix,near⟩ := Plane.supported_germ hW cf inj zero hR
  obtain ⟨S,act,out⟩ := openK.exists_homeomorph_extend H
    ((isCompact_closedBall 0 R).image openK.continuous).isClosed (image_subset_range _ _)
    (fun z h => fix (show z ∉ closedBall (0:ℂ) R from fun a => h ⟨z,a,rfl⟩))
  refine ⟨S.symm,L,c,fun z h => S.symm_apply_eq.mpr (out z (fun a =>
    h (image_subset_iff.mpr sub a))).symm,?_⟩
  have lt : Tendsto L (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,map_zero] using L.continuous.continuousAt (x := 0)
  filter_upwards [near,lt hW] with z hz hw
  change L z ∈ W at hw
  refine ⟨hw.1,S.symm_apply_eq.mpr ?_⟩
  change e (v (L z)) = S (k z)
  rw [act,hz,rel _ hw]

private theorem unit_frame (L : Spin) : ∃ F : Motion, ∀ x,
    F x = !₂[(L (read D.nonzero x)).re,(L (read D.nonzero x)).im,‖D.d‖ * height D.d x] := by
  let u := L ∘ read D.nonzero
  have add (x y) : u (x+y) = u x + u y := by
    unfold u Plane.read
    simp only [comp_apply,← map_add]
    congr 2
    apply Subtype.ext
    change foot _ _ = foot _ _ + foot _ _
    rw [foot,foot,foot,height,inner_add_right,add_div,add_smul]
    unfold height; abel
  have mul (a : ℝ) (x) : u (a • x) = a • u x := by
    unfold u Plane.read
    simp only [comp_apply,← map_smul]
    congr 2
    apply Subtype.ext
    change foot _ _ = a • foot _ _
    rw [foot,foot,height,real_inner_smul_right,mul_div_assoc,mul_smul,smul_sub]; rfl
  let f : Space →ₗᵢ[ℝ] Space := {
    toFun := fun x => !₂[(u x).re,(u x).im,‖D.d‖ * height D.d x]
    map_add' := by
      intro x y; ext i; fin_cases i <;> simp [add,height,inner_add_right,add_div,mul_add]
    map_smul' := by
      intro a x; ext i; fin_cases i <;> simp [mul,height,real_inner_smul_right,mul_div_assoc,mul_left_comm]
    norm_map' := by
      intro x
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (height D.d x • D.d) (foot D.d x) (𝕜 := ℝ) (by rw [real_inner_smul_left,foot_inner D.nonzero,mul_zero])
      rw [add_comm,show foot D.d x + height D.d x • D.d = x from sub_add_cancel _ _,norm_smul,
        Real.norm_eq_abs,← sq,← sq,mul_pow,sq_abs,← sq] at h
      have a : ‖u x‖ = ‖foot D.d x‖ := (L.norm_map _).trans ((Plane.axes D.nonzero).norm_map _)
      rw [← a,Complex.sq_norm,Complex.normSq_apply] at h
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,h]
      simp only [Real.norm_eq_abs,sq_abs]
      change (u x).re^2 + (u x).im^2 + (‖D.d‖ * height D.d x)^2 = _
      ring }
  have sur : Surjective f := LinearMap.injective_iff_surjective (f := f.toLinearMap) |>.mp f.injective
  exact ⟨(LinearIsometryEquiv.ofSurjective f sur).toAffineIsometryEquiv,fun _ => rfl⟩

theorem local_frame (L : Spin) (p c : ℂ) (w : ℝ) : ∃ F : Motion, ∀ x,
    let z := p + L (read D.nonzero x-c)
    F x = !₂[z.re,z.im,w + ‖D.d‖ * height D.d x] := by
  obtain ⟨f,hf⟩ := D.unit_frame L
  refine ⟨f.trans (AffineIsometryEquiv.constVAdd ℝ Space !₂[(p-L c).re,(p-L c).im,w]),fun x => ?_⟩
  change !₂[(p-L c).re,(p-L c).im,w] + f x = _
  rw [hf]; ext i; fin_cases i <;> simp <;> ring

#print axioms adjust
#print axioms local_frame

end Diao.Diagram
end
