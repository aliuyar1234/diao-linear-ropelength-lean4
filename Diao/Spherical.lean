module

public import Diao.Rejoin
public import Diao.Global
public import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
Use inverse stereographic projection so only one point of the diagram
sphere is missing. Even an empty face has open patches in the original
plane. Compress signed distance into a bounded band, keeping its actual
value near level zero. The direction vector need not have unit length.
-/

@[expose] public section

open Function Set Metric Topology
open scoped InnerProductSpace

noncomputable section
namespace Diao.Diagram

open Surgery
variable (D : Diagram)

def pole : Sphere := ⟨‖D.d‖⁻¹ • D.d,mem_sphere_zero_iff_norm.mpr (by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr D.nonzero)])⟩

abbrev Ground := (ℝ ∙ (D.pole : Space))ᗮ

def ground (x : Space) : D.Ground := ⟨foot D.d x,
  Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
    rw [pole,real_inner_smul_left,foot_inner D.nonzero,mul_zero])⟩

lemma ground_val (x : D.Ground) : D.ground x = x := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
  change ⟪‖D.d‖⁻¹ • D.d,x.val⟫_ℝ = 0 at h
  rw [real_inner_smul_left] at h
  have e := (mul_eq_zero.mp h).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr D.nonzero))
  exact Subtype.ext (show foot D.d x = x by rw [foot,height,e,zero_div,zero_smul,sub_zero])

def chart := (stereographic (mem_sphere_zero_iff_norm.mp D.pole.property)).symm

theorem chart_open : IsOpenEmbedding D.chart := isOpenEmbedding_stereographic_symm _

def upper (x : Space) := D.chart (D.ground x)

@[fun_prop] theorem continuous_upper : Continuous D.upper :=
  D.chart_open.continuous.comp ((continuous_foot _).subtype_mk _)

theorem upper_range : range D.upper = {D.pole}ᶜ := by
  have onto : Surjective D.ground := fun x => ⟨x,D.ground_val x⟩
  exact (onto.range_comp D.chart).trans (range_stereographic_symm _ D.pole.property)

theorem upper_iff {x y : Space} : D.upper x = D.upper y ↔ foot D.d x = foot D.d y :=
  D.chart_open.injective.eq_iff.trans Subtype.ext_iff

lemma upper_foot (x : Space) : D.upper (foot D.d x) = D.upper x := by
  apply D.upper_iff.mpr
  rw [foot,height,foot_inner D.nonzero,zero_div,zero_smul,sub_zero]

lemma flat {x : Space} (hx : x ∈ D.shadow) : foot D.d x = x := by
  obtain ⟨y,_,rfl⟩ := hx
  exact D.upper_iff.mp (D.upper_foot y)

lemma upper_inj : InjOn D.upper D.shadow := by
  intro x hx y hy eq
  exact (D.flat hx).symm.trans ((D.upper_iff.mp eq).trans (D.flat hy))

theorem spherical_shadow : IsClosedEmbedding (D.shadow.domRestrict D.upper) := by
  let _ : CompactSpace D.shadow := isCompact_iff_compactSpace.mp (D.compact.image (continuous_foot _))
  exact (D.continuous_upper.comp continuous_subtypeVal).isClosedEmbedding D.upper_inj.injective

def squash (x : ℝ) : Surgery.Axis := ⟨x/max 1 (1/2+|x|),by
  have h : 0 < max 1 (1/2+|x|) := by positivity
  have h' := le_max_right (1:ℝ) (1/2+|x|)
  exact ⟨(le_div_iff₀ h).mpr (by linarith [neg_le_abs x]),
    (div_le_iff₀ h).mpr (by linarith [le_abs_self x])⟩⟩

theorem squash_strict : StrictMono squash := by
  intro x y lt
  change x/max 1 (1/2+|x|) < y/max 1 (1/2+|y|)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> nlinarith

theorem continuous_squash : Continuous squash :=
  (continuous_id.div (continuous_const.max (continuous_const.add continuous_id.abs))
    (fun x : ℝ => by dsimp; positivity)).subtype_mk _

def press (t : ℝ) := squash (‖D.d‖*t)

theorem press_strict : StrictMono D.press := fun _ _ h =>
  squash_strict (mul_lt_mul_of_pos_left h (norm_pos_iff.mpr D.nonzero))

def pin (x : Space) : Sphere × Surgery.Axis := (D.upper x,D.press (height D.d x))

theorem pin_local (x : Space) (h : |‖D.d‖ * height D.d x| ≤ 1/2) :
    ((D.pin x).2:ℝ) = ‖D.d‖ * height D.d x := by
  change _ / max 1 (1/2+|‖D.d‖ * height D.d x|) = _
  rw [max_eq_left (by linarith),div_one]

theorem continuous_pin : Continuous D.pin := D.continuous_upper.prodMk
  (continuous_squash.comp (continuous_const.mul (continuous_height _)))

theorem injective_pin : Injective D.pin := by
  intro x y e
  obtain ⟨u,v⟩ := Prod.mk.inj e
  exact by_contra fun ne => D.height_ne ne (D.upper_iff.mp u) (D.press_strict.injective v)

def onSphere (h : Space → ℝ) := (fun x => (D.upper x,D.press (h x))) '' D.knot

theorem pin_resolution (h : Space → ℝ) : D.pin '' D.resolution h = D.onSphere h := by
  rw [resolution,image_image]
  apply image_congr
  exact fun x _ => Prod.ext (D.upper_iff.mpr (foot_raiseTo D.nonzero _ _))
    (congrArg D.press (height_raiseTo D.nonzero _ _))

theorem pin_lift {U : Set Surgery.Sphere} (hu : IsOpen U) (sub : D.upper '' D.crossings ⊆ U)
    {r : ℝ} (hr : 0 < r) : ∃ h : C(Space,ℝ), D.KeepsOver h ∧
      (∀ x, D.upper x ∉ U → h x = 0) ∧ (∀ x, |h x| ≤ r) ∧
      (∀ x ∈ D.under, h x = -r) ∧ (∀ x ∈ D.over, h x = r) ∧
      Isotopic D.knot (D.resolution h) ∧ D.pin '' D.resolution h = D.onSphere h := by
  obtain ⟨h,keep,small,away,under,over,iso⟩ := D.local_lift
    (hu.preimage D.continuous_upper) (image_subset_iff.mp sub) hr
  refine ⟨h,keep,fun x hx => away x ?_,small,under,over,iso,D.pin_resolution h⟩
  rwa [mem_preimage,D.upper_foot]

/-- A local test using `Blocks` for the last join. It is enough to find
one patch on one of the three parts where the physical map agrees with
a rigid motion in the source coordinates. The constructed knot may be
reset by the inverse motion, which also accounts for reflections. -/
theorem type_of_blocks {b : Band} (hb : IsOpenEmbedding b) (d : Division b)
    (w : Blocks Surgery.Axis Space) {h : Space → ℝ} (hc : ContinuousOn h D.knot)
    (ho : D.KeepsOver h) {r : ℝ} {p : Space} {M : Motion} (hr : 0 < r)
    (patch : ∀ x ∈ closedBall p r, ∃ i : Parts, ∃ s, D.pin x = (d.read i,s) ∧ w.join (i,s) = M x) :
    Isotopic D.knot (M.symm '' (w.join '' (Prod.map d.read id ⁻¹' D.onSphere h))) := by
  obtain ⟨G,hG,act,img⟩ := w.rejoin d hb
  let F := M.symm ∘ G ∘ D.pin
  have cf : Continuous F := M.symm.continuous.comp (hG.continuous.comp D.continuous_pin)
  have inj : Injective F := M.symm.injective.comp (hG.injective.comp D.injective_pin)
  apply Carried.isotopic
  refine ⟨F,h,cf.isOpenEmbedding_of_injective (E := Space) (F := Space) inj rfl,?_,hc,ho,?_⟩
  · refine ⟨p,0,r,hr,fun x hx => ?_⟩
    obtain ⟨i,s,eq,flat⟩ := patch x hx
    simp only [F,comp_apply,eq,act,flat,M.symm_apply_apply,add_zero]
  rw [← img,image_preimage_eq _ (d.onto.prodMap surjective_id),← D.pin_resolution,image_image,
    image_image]
  rfl

#print axioms spherical_shadow
#print axioms pin_lift
#print axioms type_of_blocks

end Diao.Diagram
end
