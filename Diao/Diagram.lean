module

public import Diao.Height
public import TauCeti.Geometry.Polygon.DoublePoint

/-!
Unoriented tame knots, their ordinary polygonal regular diagrams, and the
minimum crossing number. Count points in the projection plane, not the
preimages on the knot. The sign of the height difference on each double
fibre records which strand is on top. Altering heights in a fixed diagram
preserves knot type as long as these signs are unchanged.
-/

@[expose] public section

open Set Function Topology
open scoped InnerProductSpace

noncomputable section
namespace Diao

abbrev Polygonal := TauCeti.SimplePolygon ℝ Space

def Tame (K : Set Space) : Prop := ∃ p : Polygonal, Isotopic K (p.toPolygon.boundary ℝ)

/-- A nontrivial knot cannot be moved into a plane by an ambient isotopy. -/
def Knotted (K : Set Space) : Prop :=
  ¬ ∃ (J : Set Space) (d : Space), Isotopic K J ∧ d ≠ 0 ∧ ∀ x ∈ J, ⟪d,x⟫_ℝ = 0

structure Diagram where
  poly : Polygonal
  d : Space
  nonzero : d ≠ 0
  regular : poly.toPolygon.IsRegularProjection ℝ (foot d)

namespace Diagram
variable (D : Diagram)

def knot := D.poly.toPolygon.boundary ℝ
def visits := D.poly.toPolygon.doublePoints ℝ (foot D.d)
def crossings := foot D.d '' D.visits
def n : ℕ := D.crossings.ncard

theorem compact : IsCompact D.knot := by
  rw [knot, ← D.poly.range_realize]
  exact isCompact_range D.poly.isClosedEmbedding_realize.continuous

private theorem projection_iff {d x y : Space} (hd : d ≠ 0) :
    Polygon.projAlong ℝ (0:Space) d x = Polygon.projAlong ℝ (0:Space) d y ↔
      foot d x = foot d y := by
  rw [Polygon.projAlong_eq_projAlong_iff, foot_eq_iff hd]; rfl

private theorem proj_regular : D.poly.toPolygon.IsRegularProjection ℝ
    (Polygon.projAlong ℝ (0:Space) D.d) :=
  (Polygon.isRegularProjection_congr (fun _ _ _ _ => projection_iff D.nonzero)).mpr D.regular

theorem mem_visits {x : Space} : x ∈ D.visits ↔
    x ∈ D.knot ∧ ∃ y ∈ D.knot, y ≠ x ∧ foot D.d y = foot D.d x := Polygon.mem_doublePoints

theorem finite_visits : D.visits.Finite := by
  rw [visits, ← Polygon.doublePoints_congr (fun _ _ _ _ => projection_iff D.nonzero)]
  exact D.proj_regular.finite_doublePoints

theorem finite_crossings : D.crossings.Finite := D.finite_visits.image _

/-- Regularity excludes triple points and vertices at crossings. It also
implies actual transversality of the two projected open edges. -/
theorem transverse {i j : Fin D.poly.numVertices} {s t : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (ne : D.poly.toPolygon.edgePath ℝ i s ≠ D.poly.toPolygon.edgePath ℝ j t)
    (eq : foot D.d (D.poly.toPolygon.edgePath ℝ i s) =
      foot D.d (D.poly.toPolygon.edgePath ℝ j t)) :
    LinearIndependent ℝ ![D.poly.toPolygon (finRotate _ i) - D.poly.toPolygon i,
      D.poly.toPolygon (finRotate _ j) - D.poly.toPolygon j, D.d] := by
  exact D.proj_regular.linearIndependent_of_projAlong_eq D.poly.isSimple hs ht ne
    ((projection_iff D.nonzero).mpr eq)

theorem exists_projection (p : Polygonal) : ∃ D : Diagram, D.knot = p.toPolygon.boundary ℝ := by
  obtain ⟨d,hd,hp⟩ := Polygon.exists_ne_zero_isRegularProjection
    finrank_euclideanSpace_fin p.toPolygon (0:Space)
  exact ⟨⟨p,d,hd,(Polygon.isRegularProjection_congr (fun _ _ _ _ => projection_iff hd)).mp hp⟩,rfl⟩

def KeepsOver (h : Space → ℝ) : Prop :=
  ∀ x ∈ D.knot, ∀ y ∈ D.knot, foot D.d x = foot D.d y →
    height D.d x < height D.d y → h x < h y

def resolution (h : Space → ℝ) : Set Space := (fun x => raiseTo D.d x (h x)) '' D.knot

theorem height_ne {x y : Space} (hne : x ≠ y) (e : foot D.d x = foot D.d y) :
    height D.d x ≠ height D.d y := by
  intro he
  unfold foot at e
  rw [he] at e
  exact hne (sub_left_inj.mp e)

/-- The secant slope on a double fibre is independent of the choice of
its first endpoint. Extend its logarithm, so no new zero scale is possible. -/
private theorem scale_at_crossings {h : Space → ℝ} (hh : D.KeepsOver h) :
    ∃ c : C(Space, ℝ), (∀ u, 0 < c u) ∧ ∀ x ∈ D.knot, ∀ y ∈ D.knot,
      foot D.d x = foot D.d y → c (foot D.d x) * (height D.d x - height D.d y) = h x - h y := by
  let p := D.poly.toPolygon.doublePointPartner ℝ (foot D.d)
  let m (x : Space) := (h x - h (p x)) / (height D.d x - height D.d (p x))
  have same {x y : Space} (hx : x ∈ D.knot) (hy : y ∈ D.knot)
      (ne : x ≠ y) (e : foot D.d x = foot D.d y) : y = p x :=
    D.regular.eq_doublePointPartner hx hy ne.symm e.symm
  have descend (x y : D.visits) (e : foot D.d x = foot D.d y) :
      Real.log (m x) = Real.log (m y) := by
    rcases eq_or_ne (x:Space) y with he|he
    · rw [he]
    have hx := (D.mem_visits.mp x.property).1
    have hy := (D.mem_visits.mp y.property).1
    have h₁ : (y:Space) = p x := same hx hy he e
    have h₂ : (x:Space) = p y := same hy hx he.symm e.symm
    unfold m
    rw [← h₁, ← h₂, ← neg_sub (h x) (h y), ← neg_sub (height D.d x) (height D.d y),
      neg_div_neg_eq]
  let _ : Finite D.visits := D.finite_visits.to_subtype
  obtain ⟨f,hf⟩ := extend_fibres (fun x : D.visits => foot D.d x)
    ((continuous_foot _).comp continuous_subtypeVal) (fun x => Real.log (m x))
    continuous_of_discreteTopology descend
  refine ⟨⟨fun z => Real.exp (f z), Real.continuous_exp.comp f.continuous⟩,
    fun _ => Real.exp_pos _, ?_⟩
  intro x hx y hy e
  rcases eq_or_ne x y with rfl|ne
  · simp
  have hxy := D.height_ne ne e
  have slope : 0 < (h x - h y) / (height D.d x - height D.d y) := by
    rcases hxy.lt_or_gt with hlt|hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (hh x hx y hy e hlt)) (sub_neg.mpr hlt)
    exact div_pos (sub_pos.mpr (hh y hy x hx e.symm hgt)) (sub_pos.mpr hgt)
  have recover : f (foot D.d x) = Real.log (m x) :=
    hf ⟨x,D.mem_visits.mpr ⟨hx,y,hy,ne.symm,e.symm⟩⟩
  change Real.exp (f (foot D.d x)) * _ = _
  rw [recover]
  unfold m
  rw [← same hx hy ne e,Real.exp_log slope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)]

theorem isotopic_resolution {h : Space → ℝ} (hc : ContinuousOn h D.knot)
    (ho : D.KeepsOver h) : Isotopic D.knot (D.resolution h) := by
  obtain ⟨c,hc',slope⟩ := D.scale_at_crossings ho
  let _ : CompactSpace D.knot := isCompact_iff_compactSpace.mp D.compact
  let r (x : D.knot) := h x - c (foot D.d x) * height D.d x
  have cr : Continuous r := (continuousOn_iff_continuous_domRestrict.mp hc).sub
    ((c.continuous.comp ((continuous_foot _).comp continuous_subtypeVal)).mul
      ((continuous_height _).comp continuous_subtypeVal))
  have hr (x y : D.knot) (e : foot D.d x = foot D.d y) : r x = r y := by
    have he := slope _ x.property _ y.property e
    rw [mul_sub] at he
    unfold r
    rw [← e]
    linarith
  obtain ⟨b,hb⟩ := extend_fibres (fun x : D.knot => foot D.d x)
    ((continuous_foot _).comp continuous_subtypeVal) r cr hr
  exact isotopic_height D.nonzero c b hc' fun x hx => by
    rw [show b (foot D.d x) = h x - c (foot D.d x) * height D.d x from hb ⟨x,hx⟩]
    ring

theorem flatten (hz : D.n = 0) : Isotopic D.knot (foot D.d '' D.knot) := by
  have empty := (ncard_eq_zero D.finite_crossings).mp hz
  have order : D.KeepsOver (fun _ => 0) := by
    intro x hx y hy he hlt
    have ne : y ≠ x := fun eq => hlt.ne (congrArg (height D.d) eq.symm)
    have h : foot D.d x ∈ D.crossings := ⟨x,D.mem_visits.mpr ⟨hx,y,hy,ne,he.symm⟩,rfl⟩
    exact (empty ▸ h : foot D.d x ∈ (∅ : Set Space)).elim
  simpa [resolution,raiseTo] using D.isotopic_resolution continuousOn_const order

end Diagram

def counts (K : Set Space) : Set ℕ := {n | ∃ D : Diagram, Isotopic K D.knot ∧ D.n = n}
def cr (K : Set Space) : ℕ := sInf (counts K)

variable {K : Set Space}

theorem Tame.minimal (h : Tame K) : ∃ D : Diagram, Isotopic K D.knot ∧ D.n = cr K := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨D,hD⟩ := Diagram.exists_projection p
  have ne : (counts K).Nonempty := ⟨D.n,D,hD.symm ▸ hp,rfl⟩
  exact Nat.sInf_mem ne

theorem cr_le {D : Diagram} (h : Isotopic K D.knot) : cr K ≤ D.n :=
  Nat.sInf_le (s := counts K) ⟨D,h,rfl⟩

theorem cr_pos (ht : Tame K) (hk : Knotted K) : 0 < cr K := by
  obtain ⟨D,hi,hn⟩ := ht.minimal
  apply Nat.pos_of_ne_zero
  intro hz
  refine hk ⟨_,D.d,hi.trans (D.flatten (hn.trans hz)),D.nonzero,?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact foot_inner D.nonzero x

#print axioms Diagram.transverse
#print axioms Diagram.isotopic_resolution
#print axioms Tame.minimal
#print axioms cr_le
#print axioms cr_pos

end Diao
end
