module

public import Diao.Funnel

/-! Window data sufficient to make a new material. The label and
angular coordinates are related by an arbitrary homeomorphism.
Its direction is measured on the sphere, with the window on the left. -/

@[expose] public section

open Set Function Topology Filter Metric

noncomputable section
namespace Diao
open Diagram (Grid)
open Surgery (Sphere)
open Plot (Phase Cylinder)
open Paint.Radial (disk)
open Paint.Radial renaming point → beam

variable {D : Diagram} {g : D.Guard} {p : Material g} {n : ℕ}
  {A : Set Sphere} {edge : Label n → Sphere}

namespace Bearing

def plain (F : Cylinder → Sphere) (e : Label n ≃ₜ Phase) (z : Grid) := F (z.1,e z.2)

lemma wrap_map {T : ℝ} (h : 0 < T) {F : ℝ × AddCircle T → Sphere} (b : IsOpenEmbedding F) :
    Map (fun p : Grid => F (p.1,p.2)) := by
  let _ : Fact (0 < T) := ⟨h⟩
  have q := (AddCircle.isCoveringMap_coe T).isLocalHomeomorph
  refine ⟨b.continuous.comp (continuous_fst.prodMk ((AddCircle.continuous_mk' T).comp continuous_snd)),
    b.isOpenMap.comp ((Homeomorph.refl ℝ).isOpenMap.prodMap q.isOpenMap),fun p => ?_⟩
  obtain ⟨S,o,k,i⟩ := q.isLocallyInjective p.2
  exact ⟨Prod.snd ⁻¹' S,o.preimage continuous_snd,k,fun _ v _ w e =>
    Prod.ext (Prod.mk.inj (b.injective e)).1 (i v w (Prod.mk.inj (b.injective e)).2)⟩

lemma plain_map {F : Cylinder → Sphere} (b : IsOpenEmbedding F) (e : Label n ≃ₜ Phase) :
    Map (plain F e) := wrap_map (Belt.pos n) (b.comp ((Homeomorph.refl ℝ).prodCongr e).isOpenEmbedding)

def Guided (A : Set Sphere) (edge : Label n → Sphere) :=
  ∃ (f : Grid → Sphere) (x : ℝ), Map f ∧ Direct f ∧
    (∀ z, f z ∈ A ↔ z.1 ≤ x) ∧ ∀ y : ℝ, f (x,y) = edge y

lemma Guided.test (h : Guided A edge) {f : Grid → Sphere} (m : Map f) {x s : ℝ}
    {Y Z : ℝ → ℝ} (c : Continuous Y) (i : StrictMono Y) (l : StrictMono Z)
    (meet : ∀ᶠ t in 𝓝 s, f (x,Y t) = edge (Z t) ∧ Side f A x (Y t)) : Direct f := by
  obtain ⟨g,y,a,b,k,d⟩ := h
  refine (m.parallel a c i l (x := x) (y := y) (s := s) (A := A) ?_).mpr b
  exact meet.mono fun _ ht => ⟨ht.1.trans (d _).symm,ht.2,Eventually.of_forall k⟩

end Bearing

namespace Material

def Caps.Guided (C : Caps p) := ∀ i, Bearing.Guided (disk (C.k i) 1) (p.names i).edge

def Ready (p : Material g) := g.Buffered p.U ∧ ∃ C : Caps p, C.Collared ∧ C.Guided

structure Channel (D : Diagram) (A : Set Sphere) (edge : Label n → Sphere) where
  F : Cylinder → Sphere
  emb : IsOpenEmbedding F
  level : ℝ
  room : Paint.Region A
  side : ∀ z, F z ∈ A ↔ z.1 ≤ level
  rim : frontier A = range (fun z => F (level,z))
  angle : Label n ≃ₜ Phase
  atEdge : ∀ z, F (level,angle z) = edge z
  direct : Bearing.Direct (Bearing.plain F angle)
  marks : ∀ z, edge z ∈ D.upper '' D.knot ↔ z ∈ range label
  along : ∀ᶠ r in 𝓝 level, ∀ z, F (r,z) ∈ D.upper '' D.knot ↔ F (level,z) ∈ D.upper '' D.knot

namespace Channel
variable (a : Channel D A edge)
include a

lemma guided : Bearing.Guided A edge := ⟨_,_,Bearing.plain_map a.emb a.angle,a.direct,
  fun _ => a.side _,fun _ => a.atEdge _⟩

lemma full : range edge = frontier A := by
  rw [← funext a.atEdge,a.rim]
  exact a.angle.surjective.range_comp (fun z => a.F (a.level,z))

lemma closed : IsClosedEmbedding edge := by
  rw [← funext a.atEdge]
  let _ : Fact (0 < Belt.period n) := ⟨Belt.pos n⟩
  exact (a.emb.continuous.comp (continuous_const.prodMk a.angle.continuous)).isClosedEmbedding
    (fun _ _ e => a.angle.injective (Prod.mk.inj (a.emb.injective e)).2)

lemma inside (p) : a.F p ∈ interior A ↔ p.1 < a.level := by
  have eq : a.F ⁻¹' A = Iic a.level ×ˢ univ := by ext z; simp [a.side]
  change p ∈ a.F ⁻¹' interior A ↔ _
  rw [a.emb.isOpenMap.preimage_interior_eq_interior_preimage a.emb.continuous,eq,
    interior_prod_eq,interior_Iic,interior_univ,mem_prod,and_iff_left (mem_univ _)]; rfl

theorem cap : ∃ k : ℂ → Sphere, IsOpenEmbedding k ∧ disk k 1 = A ∧
    ∃ r > (1:ℝ), ∀ t ∈ Icc (1:ℝ) r, ∀ z,
      beam k t z ∈ D.upper '' D.knot ↔ beam k 1 z ∈ D.upper '' D.knot := by
  obtain ⟨k,e,eq,h⟩ := a.room.funnel a.emb a.side a.rim
  have c : Tendsto (fun t => a.level + Real.log t) (𝓝 1) (𝓝 a.level) := by
    simpa using (show ContinuousAt (fun t => a.level + Real.log t) 1 from
      continuousAt_const.add (Real.continuousAt_log one_ne_zero)).tendsto
  obtain ⟨l,u,⟨lo,hi⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (c.eventually a.along)
  refine ⟨k,e,eq,(1+u)/2,by linarith,?_⟩
  intro t m z
  have here := h (Real.log t) (Real.log_nonneg m.1) z
  rw [Real.exp_log (one_pos.trans_le m.1)] at here
  have atOne := h 0 le_rfl z
  rw [Real.exp_zero,add_zero] at atOne
  rw [here,atOne]
  exact sub (show t ∈ Ioo l u from ⟨lo.trans_le m.1,by linarith [m.2]⟩) z

#print axioms cap

end Channel
end Material
end Diao
end
