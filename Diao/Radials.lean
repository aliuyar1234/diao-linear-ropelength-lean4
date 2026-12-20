module

public import Diao.CompassRose
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies

/-! The outer disk of a window and the last contact of each
radial line with a smaller, possibly non-star-shaped aperture. -/

@[expose] public section

open Set Function Topology Filter Metric TauCeti

noncomputable section
namespace Diao.Paint
open Plot (Phase)
open Surgery (Sphere)

lemma image_open {X : Type} [TopologicalSpace X] {k : X → Sphere} (h : IsOpenEmbedding k) (S : Set X) :
    interior (k '' S) = k '' interior S := by
  refine subset_antisymm ?_ (h.isOpenMap.image_interior_subset _)
  intro p hp
  obtain ⟨x,m,rfl⟩ := interior_subset hp
  refine ⟨x,?_,rfl⟩
  have := preimage_interior_subset_interior_preimage (t := k '' S) h.continuous
    (show x ∈ k ⁻¹' interior (k '' S) from hp)
  rwa [preimage_image_eq _ h.injective] at this

lemma image_edge {X : Type} [TopologicalSpace X] [T2Space X] {k : X → Sphere} (h : IsOpenEmbedding k)
    {S : Set X} (m : IsCompact S) : frontier (k '' S) = k '' frontier S := by
  rw [(m.image h.continuous).isClosed.frontier_eq,m.isClosed.frontier_eq,image_sdiff h.injective,image_open h]

namespace Radial

abbrev clock : Phase ≃ₜ sphere (0:ℂ) 1 := AddCircle.homeomorphCircle one_ne_zero
def w (z : Phase) : ℂ := (clock z).val
@[fun_prop] lemma cont : Continuous w := continuous_subtypeVal.comp clock.continuous
lemma norm (z) : ‖w z‖ = 1 := mem_sphere_zero_iff_norm.mp (clock z).property
lemma inj : Injective w := Subtype.val_injective.comp clock.injective
lemma onto {x : ℂ} (m : ‖x‖ = 1) : ∃ z, w z = x := by
  obtain ⟨z,h⟩ := clock.surjective ⟨x,mem_sphere_zero_iff_norm.mpr m⟩
  exact ⟨z,congrArg Subtype.val h⟩

lemma radial {r : ℝ} (h : 0 ≤ r) (z) : ‖r • w z‖ = r := by
  rw [norm_smul,norm,mul_one,Real.norm_eq_abs,abs_of_nonneg h]

lemma polar {x : ℂ} {r : ℝ} (h : 0 < r) (e : ‖x‖ = r) : ∃ z, r • w z = x := by
  obtain ⟨z,d⟩ := onto (x := r⁻¹ • x) (by
    rw [norm_smul,e,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne'])
  exact ⟨z,by rw [d,smul_inv_smul₀ h.ne']⟩

variable {k : ℂ → Sphere} {R : ℝ} {A : Set Sphere}

def point (k : ℂ → Sphere) (r : ℝ) (z : Phase) := k (r • w z)
def disk (k : ℂ → Sphere) (R : ℝ) := k '' closedBall 0 R

lemma eq (emb : IsOpenEmbedding k) {r s : ℝ} {z y} (a : 0 < r) (b : 0 < s)
    (e : point k r z = point k s y) : r = s ∧ z = y := by
  have d : r • w z = s • w y := emb.injective e
  obtain rfl : r = s := (radial a.le z).symm.trans ((congrArg Norm.norm d).trans (radial b.le y))
  exact ⟨rfl,inj (smul_right_injective ℂ a.ne' d)⟩

lemma inside (emb : IsOpenEmbedding k) (h : 0 < R) : interior (disk k R) = k '' ball 0 R := by
  rw [disk,image_open emb,interior_closedBall _ h.ne']

lemma border (emb : IsOpenEmbedding k) (h : 0 < R) : frontier (disk k R) = range (point k R) := by
  rw [disk,image_edge emb (isCompact_closedBall _ _),frontier_closedBall _ h.ne']
  refine subset_antisymm ?_ (range_subset_iff.mpr fun z => ⟨_,mem_sphere_zero_iff_norm.mpr (radial h.le z),rfl⟩)
  rintro _ ⟨x,m,rfl⟩
  obtain ⟨z,rfl⟩ := polar h (mem_sphere_zero_iff_norm.mp m)
  exact mem_range_self z

lemma circle (emb : IsOpenEmbedding k) (h : 0 < R) : IsJordanCurve (frontier (disk k R)) := by
  rw [disk,image_edge emb (isCompact_closedBall _ _),frontier_closedBall _ h.ne']
  exact (isJordanCurve_sphere _ h).image emb.continuous.continuousOn emb.injective.injOn

lemma region (emb : IsOpenEmbedding k) (h : 0 < R) : Region (disk k R) := by
  have c : IsClosed (disk k R) := ((isCompact_closedBall _ _).image emb.continuous).isClosed
  have con : IsConnected (interior (disk k R)) := by
    rw [inside emb h]; exact (isConnected_ball h).image _ emb.continuous.continuousOn
  exact ⟨c,exterior c con (circle emb h),con.2⟩

def Single (k : ℂ → Sphere) (A : Set Sphere) (z : Phase) :=
  {t : ℝ | 0 < t ∧ point k t z ∈ frontier A}.Subsingleton

structure Aperture (k : ℂ → Sphere) (R : ℝ) (A : Set Sphere) : Prop where
  closed : IsClosed A
  con : IsPreconnected (interior A)
  jordan : IsJordanCurve (frontier A)
  small : A ⊆ k '' ball 0 R
  origin : k 0 ∈ interior A

namespace Aperture

lemma round (emb : IsOpenEmbedding k) {r} (a : 0 < r) (b : r < R) : Aperture k R (disk k r) :=
  ⟨(region emb a).closed,(region emb a).con,circle emb a,image_mono (closedBall_subset_ball b),
    by rw [inside emb a]; exact mem_image_of_mem _ (mem_ball_self a)⟩

lemma single (emb : IsOpenEmbedding k) {r} (a : 0 < r) (z) : Single k (disk k r) z := by
  have only (t) (m : 0 < t ∧ point k t z ∈ frontier (disk k r)) : t = r := by
    obtain ⟨y,h⟩ := (border emb a).subset m.2
    exact (eq emb m.1 a h.symm).1
  exact fun x m y n => (only x m).trans (only y n).symm

variable (d : Aperture k R A)
include d

lemma last (emb : IsOpenEmbedding k) (h : 0 < R) (z) : ∃ t ∈ Ioo 0 R,
    point k t z ∈ frontier A ∧ ∀ r, t < r → point k r z ∉ A := by
  let f := fun t => point k t z
  have cf : Continuous f := by unfold f point; fun_prop
  have zero : f 0 ∈ interior A := by simpa [f,point] using d.origin
  have bound (r) (a : 0 ≤ r) (m : f r ∈ A) : r < R := by
    have n : r • w z ∈ ball (0:ℂ) R := emb.injective.mem_set_image.mp (d.small m)
    exact (radial a z).symm.trans_lt (mem_ball_zero_iff.mp n)
  let S := Icc 0 R ∩ f ⁻¹' A
  obtain ⟨t,m,top⟩ := (isCompact_Icc.inter_right (d.closed.preimage cf)).exists_isMaxOn
    (show S.Nonempty from ⟨0,left_mem_Icc.mpr h.le,show f 0 ∈ A from interior_subset zero⟩) continuousOn_id
  have push (x) (l : 0 ≤ x) (v : f x ∈ interior A) : x < t := by
    obtain ⟨y,p,q⟩ := (eventually_mem_nhdsWithin (s := Ioi x) |>.and
      (eventually_nhdsWithin_of_eventually_nhds (cf.continuousAt.eventually (isOpen_interior.eventually_mem v)))).exists
    exact lt_of_lt_of_le p (top ⟨⟨l.trans p.le,bound _ (l.trans p.le) (interior_subset q) |>.le⟩,
      show f y ∈ A from interior_subset q⟩)
  have pos := push 0 le_rfl zero
  refine ⟨t,⟨pos,bound _ pos.le m.2⟩,⟨subset_closure m.2,fun a => lt_irrefl _ (push t pos.le a)⟩,
    fun r l a => l.not_ge (top ⟨⟨(pos.trans l).le,(bound r (pos.trans l).le a).le⟩,a⟩)⟩

end Aperture

#print axioms Aperture.last

end Radial
end Diao.Paint
end
