module

public import Diao.Chart
public import TauCeti.Topology.JordanCurve.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Complex.Basic

/-!
Planar representatives of tame knots are Jordan curves, even if the
ambient isotopy that put them in the plane was not PL. Lift a bounded
change of coordinates in that plane without changing the normal height.
-/

@[expose] public section

open Function Set Topology Metric Module
open scoped InnerProductSpace

noncomputable section
namespace Diao

def round (d : Space) := {x : Space | ⟪d,x⟫_ℝ = 0 ∧ ‖x‖ = 1}

variable {K J : Set Space} {d : Space}

theorem Tame.jordan (ht : Tame K) : TauCeti.IsJordanCurve K := by
  obtain ⟨p,hp⟩ := ht
  obtain ⟨H,time,_,rfl⟩ := hp.symm
  have c : Continuous (fun x => (H (1,x)).2) :=
    (H.continuous.comp (continuous_const.prodMk continuous_id)).snd
  apply p.isSimple.isJordanCurve_boundary.image c.continuousOn
  intro x _ y _ e
  exact congrArg Prod.snd (H.injective (Prod.ext ((time (1,x)).trans (time (1,y)).symm) e))

namespace Plane

abbrev P (d : Space) := (ℝ ∙ d)ᗮ

def axes (hd : d ≠ 0) : P d ≃ₗᵢ[ℝ] ℂ := by
  let _ : Fact (finrank ℝ Space = 2+1) := ⟨by simp [Space]⟩
  have dim : finrank ℝ (P d) = finrank ℝ ℂ :=
    (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hd).trans
      Complex.finrank_real_complex.symm
  exact (stdOrthonormalBasis ℝ (P d)).repr.trans
    ((stdOrthonormalBasis ℝ ℂ).reindex (finCongr dim.symm)).repr.symm

variable (hd : d ≠ 0)

def read (x : Space) := axes hd ⟨foot d x,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  (foot_inner hd x)⟩

def write (z : ℂ) : Space := (axes hd).symm z

lemma flat (z : ℂ) : ⟪d,write hd z⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp ((axes hd).symm z).property

@[fun_prop] theorem continuous_read : Continuous (read hd) :=
  (axes hd).continuous.comp ((continuous_foot _).subtype_mk _)

@[fun_prop] theorem continuous_write : Continuous (write hd) :=
  continuous_subtypeVal.comp (axes hd).symm.continuous

lemma write_read (x : Space) : write hd (read hd x) = foot d x := by
  simp only [read,write,LinearIsometryEquiv.symm_apply_apply]

lemma read_write (z : ℂ) : read hd (write hd z) = z := by
  have e : foot d (write hd z) = write hd z := by rw [foot,height,flat,zero_div,zero_smul,sub_zero]
  rw [read,← LinearIsometryEquiv.eq_symm_apply]
  exact Subtype.ext e

def coords : Space ≃ₜ ℂ × ℝ where
  toFun x := (read hd x,height d x)
  invFun u := write hd u.1 + u.2 • d
  left_inv x := by simp only [write_read,foot,sub_add_cancel]
  right_inv u := by
    apply Prod.ext
    · have eq : read hd (write hd u.1 + u.2 • d) = read hd (write hd u.1) :=
        congrArg (axes hd) (Subtype.ext (foot_add hd _ _))
      exact eq.trans (read_write hd _)
    dsimp only
    rw [height_add hd,height,flat,zero_div,zero_add]
  continuous_toFun := (continuous_read _).prodMk (continuous_height _)
  continuous_invFun := by fun_prop

lemma circle : write hd '' sphere (0:ℂ) 1 = round d := by
  have norm (z) : ‖write hd z‖ = ‖z‖ := (axes hd).symm.norm_map _
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨flat hd z,(norm z).trans (mem_sphere_zero_iff_norm.mp hz)⟩
  rintro ⟨h,hx⟩
  have e : write hd (read hd x) = x := by rw [write_read,foot,height,h,zero_div,zero_smul,sub_zero]
  exact ⟨read hd x,mem_sphere_zero_iff_norm.mpr (by rw [← norm,e,hx]),e⟩

lemma shadow (hJ : TauCeti.IsJordanCurve J) (h : ∀ x ∈ J, ⟪d,x⟫_ℝ = 0) :
    TauCeti.IsJordanCurve (read hd '' J) ∧ write hd '' (read hd '' J) = J := by
  have eq (x) (hx : x ∈ J) : write hd (read hd x) = x := by
    rw [write_read,foot,height,h x hx,zero_div,zero_smul,sub_zero]
  refine ⟨hJ.image (continuous_read hd).continuousOn ?_,?_⟩
  · intro x hx y hy he
    exact (eq _ hx).symm.trans ((congrArg (write hd) he).trans (eq _ hy))
  rw [image_image]
  exact (image_congr (g := id) eq).trans (image_id _)

theorem lift (H : ℂ ≃ₜ ℂ) {C : ℝ} (bound : ∀ z, ‖H z - z‖ ≤ C) (A : Set ℂ) :
    Isotopic (write hd '' A) (write hd '' (H '' A)) := by
  let F := (coords hd).trans ((H.prodCongr (Homeomorph.refl ℝ)).trans (coords hd).symm)
  have image : F '' (write hd '' A) = write hd '' (H '' A) := by
    rw [image_image,image_image]
    apply image_congr
    intro z _
    change write hd (H (read hd (write hd z))) + height d (write hd z) • d = _
    rw [read_write,height,flat,zero_div,zero_smul,add_zero]
  rw [← image]
  apply Isotopic.bounded F (C := C)
  intro x
  have e : F x - x = write hd (H (read hd x)) - write hd (read hd x) := by
    change write hd (H (read hd x)) + height d x • d - x = _
    rw [write_read,foot]; abel
  rw [e,← dist_eq_norm]
  change dist ((axes hd).symm (H (read hd x))) ((axes hd).symm (read hd x)) ≤ C
  rw [LinearIsometryEquiv.dist_map,dist_eq_norm]
  exact bound _

end Plane

#print axioms Tame.jordan
#print axioms Plane.lift

end Diao
end
