module

public import Diao.FirstExit
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Cylindrical coordinates on both open sides of a given seam. The
transverse coordinate increases towards the true side. -/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)
open Diagram (Grid)

abbrev Phase := AddCircle (1:ℝ)
abbrev Cylinder := ℝ × Phase

def wrap (p : Grid) : Cylinder := (p.1,p.2)

@[fun_prop] lemma continuous_wrap : Continuous wrap :=
  continuous_fst.prodMk ((AddCircle.continuous_mk' _).comp continuous_snd)

lemma wrap_open : IsOpenMap wrap :=
  (Homeomorph.refl ℝ).isOpenMap.prodMap
    (show IsOpenMap (fun y : ℝ => (y : Phase)) from QuotientAddGroup.isOpenMap_coe)

lemma wrap_inj {a : ℝ} {p q : Grid} (hp : p.2 ∈ Ico a (a+1)) (hq : q.2 ∈ Ico a (a+1))
    (e : wrap p = wrap q) : p = q :=
  Prod.ext (congrArg Prod.fst (show wrap p = wrap q from e) : (wrap p).1 = (wrap q).1)
    (AddCircle.injOn_coe_Ico 1 a hp hq (congrArg Prod.snd e))

variable {A : Seam} {z : Sphere}

structure Equator (A : Seam) where
  f : Cylinder → Sphere
  emb : IsOpenEmbedding f
  wall : range (fun y => f (0,y)) = A.J
  side : ∀ p b, f p ∈ A.side b ↔ 0 < signed b p.1

namespace Equator

def angular : Phase ≃ₜ sphere (0:ℂ) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans Circle.homeomorphSphere

def polar : Cylinder ≃ₜ ({0}ᶜ : Set ℂ) :=
  ((Homeomorph.prodComm _ _).trans (angular.prodCongr Real.expOrderIso.toHomeomorph)).trans
    (homeomorphUnitSphereProd ℂ).symm

lemma norm_polar (p : Cylinder) : ‖(polar p).val‖ = Real.exp p.1 := by
  change ‖Real.exp p.1 • (angular p.2).val‖ = _
  rw [norm_smul,mem_sphere_zero_iff_norm.mp (angular p.2).property,mul_one,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

lemma disk {f : ℂ → Sphere} (emb : IsOpenEmbedding f) (rim : f '' sphere 0 1 = A.J)
    (out : z ∈ A.side true) (miss : z ∉ range f) : f '' ball 0 1 = A.side false := by
  let U := f '' ball 0 1
  have op : IsOpen U := emb.isOpenMap _ isOpen_ball
  have con : IsConnected U := (isConnected_ball one_pos).image _ emb.continuous.continuousOn
  have cl : closure U ⊆ f '' closedBall 0 1 := closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image emb.continuous).isClosed
  have r : Region A.J U := by
    refine ⟨op,con,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩ h
      have k := emb.injective.mem_set_image.mp (rim.symm.subset h)
      exact (mem_ball.mp hx).ne (mem_sphere.mp k)
    rw [op.frontier_eq,← rim,← closedBall_sdiff_ball,image_sdiff emb.injective]
    exact sdiff_subset_sdiff_left cl
  obtain ⟨y,hy⟩ := con.1
  rcases A.all (r.off hy) with h|h
  · exact r.eq (A.reg false) ⟨y,hy,h⟩
  exact (miss (image_subset_range _ _ ((r.eq (A.reg true) ⟨y,hy,h⟩).symm.subset out))).elim

theorem exists_for (A : Seam) : Nonempty (Equator A) := by
  obtain ⟨z,hz⟩ := (A.reg true).con.1
  obtain ⟨k,emb,ran,rim⟩ := round_chart A.jordan ((A.reg true).off hz)
  have inner := disk emb rim hz (by rw [ran]; simp)
  let f (p : Cylinder) := k (polar p)
  have b : IsOpenEmbedding f := emb.comp (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    polar.isOpenEmbedding)
  have eq (p) : f p ∈ A.J ↔ p.1 = 0 := by
    rw [← rim]; unfold f
    rw [emb.injective.mem_set_image,mem_sphere_zero_iff_norm,norm_polar,Real.exp_eq_one_iff]
  have left (p) : f p ∈ A.side false ↔ p.1 < 0 := by
    rw [← inner]; unfold f
    rw [emb.injective.mem_set_image,mem_ball_zero_iff,norm_polar,Real.exp_lt_one_iff]
  refine ⟨f,b,?_,?_⟩
  · refine subset_antisymm (range_subset_iff.mpr fun y => (eq _).mpr rfl) ?_
    rintro x hx
    obtain ⟨u,m,rfl⟩ := rim.symm.subset hx
    have ne : u ≠ 0 := ne_of_mem_sphere m one_ne_zero
    obtain ⟨⟨t,s⟩,e⟩ := polar.surjective ⟨u,ne⟩
    have hit : f (t,s) = k u := congrArg k (congrArg Subtype.val e)
    obtain rfl : t = 0 := (eq _).mp (hit.symm ▸ hx)
    exact ⟨s,hit⟩
  rintro p (_|_)
  · simpa [signed] using left p
  change _ ↔ 0 < p.1
  refine ⟨fun h => lt_of_le_of_ne (le_of_not_gt fun a => A.opposite h ((left p).mpr a))
    (fun e => (A.reg true).off h ((eq p).mpr e.symm)),fun h => ?_⟩
  exact (A.all (mt (eq p).mp h.ne')).resolve_left fun a => h.asymm ((left p).mp a)

variable (B : Equator A)

def line (p : Grid) := B.f (wrap p)

@[fun_prop] lemma cont : Continuous B.line := B.emb.continuous.comp continuous_wrap

lemma op : IsOpenMap B.line := B.emb.isOpenMap.comp wrap_open

lemma at_wall (p) : B.f p ∈ A.J ↔ p.1 = 0 := by
  rw [← B.wall]
  exact ⟨fun ⟨_,e⟩ => congrArg Prod.fst (B.emb.injective e.symm),
    fun h => ⟨p.2,congrArg B.f (Prod.ext h.symm rfl)⟩⟩

lemma angular_inj : Injective (fun y => B.f (0,y)) :=
  fun _ _ e => (Prod.mk.inj (B.emb.injective e)).2

include B in
lemma roll (X : Set Sphere) (fin : X.Finite) : ∃ C : Equator A, C.line 0 ∉ X := by
  obtain ⟨u,hu⟩ := (fin.preimage B.angular_inj.injOn).exists_notMem
  let h := (Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight u)
  have wall : range (fun y => B.f (h (0,y))) = A.J :=
    ((Homeomorph.addRight u).surjective.range_comp (fun y => B.f (0,y))).trans B.wall
  refine ⟨⟨B.f ∘ h,B.emb.comp h.isOpenEmbedding,wall,fun p b => B.side _ b⟩,?_⟩
  change B.f (0,(↑(0:ℝ) : Phase) + u) ∉ X
  simpa using (show B.f (0,u) ∉ X from hu)

lemma representative (no : B.line 0 ≠ z) (m : z ∈ A.J) :
    ∃ y ∈ Ioo (0:ℝ) 1, B.line (0,y) = z := by
  obtain ⟨a,rfl⟩ := B.wall.symm.subset m
  obtain ⟨y,hy,rfl⟩ := AddCircle.eq_coe_Ico a
  exact ⟨y,⟨hy.1.lt_of_ne (by rintro rfl; exact no rfl),hy.2⟩,rfl⟩

#print axioms exists_for
#print axioms roll

end Equator
end Diao.Plot
end
