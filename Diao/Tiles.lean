module

public import Diao.Tracks

/-!
Pasting parts of a thickened diagram. The source sets are in the same
parameter space, not disjoint copies. On a common section the label of
*each point of the section* is prescribed. For gluing we need both that
the two maps agree there and that their images have no other intersection.
No hypotheses on connectedness or number of marks are needed.
-/

@[expose] public section

open Set Metric Function Topology
open scoped Classical

noncomputable section
namespace Diao

structure Tile where
  src : Set Space
  f : Space → Space
  closed : IsClosed src
  cont : ContinuousOn f src
  inj : InjOn f src

namespace Tile

def target (X : Tile) := X.f '' X.src
def trace (X : Tile) (K : Set Space) := X.f '' (X.src ∩ K)

/-- A single coordinate patch in the source, not necessarily near a strand. -/
def RigidSpot (X : Tile) : Prop := ∃ p : Space, ∃ r > (0:ℝ), ∃ E : Space ≃ᵃⁱ[ℝ] Space,
  closedBall p r ⊆ X.src ∧ EqOn X.f E (closedBall p r)

structure Fits (X Y : Tile) : Prop where
  agree : EqOn X.f Y.f (X.src ∩ Y.src)
  meet : X.target ∩ Y.target ⊆ X.f '' (X.src ∩ Y.src)

variable {X Y Z : Tile}

theorem Fits.disjoint (dom : Disjoint X.src Y.src) (ran : Disjoint X.target Y.target) :
    X.Fits Y := by
  refine ⟨?_,?_⟩
  · rw [dom.inter_eq]; exact eqOn_empty _ _
  rw [ran.inter_eq]; exact empty_subset _

theorem Fits.identify (h : X.Fits Y) {x y : Space} (hx : x ∈ X.src) (hy : y ∈ Y.src)
    (e : X.f x = Y.f y) : x = y := by
  obtain ⟨z,hz,eq⟩ := h.meet ⟨⟨x,hx,e⟩,y,hy,rfl⟩
  have yz := Y.inj hz.2 hy ((h.agree hz).symm.trans eq)
  exact (X.inj hx hz.1 (e.trans eq.symm)).trans yz

def paste (X Y : Tile) := X.src.piecewise X.f Y.f

lemma paste_left (X Y : Tile) : EqOn (paste X Y) X.f X.src := piecewise_eqOn _ _ _

lemma paste_right (h : X.Fits Y) : EqOn (paste X Y) Y.f Y.src := by
  intro x hx
  by_cases hx' : x ∈ X.src
  · exact (paste_left _ _ hx').trans (h.agree ⟨hx',hx⟩)
  exact piecewise_eq_of_notMem _ _ _ hx'

def weld (h : X.Fits Y) : Tile where
  src := X.src ∪ Y.src
  f := paste X Y
  closed := X.closed.union Y.closed
  cont := (X.cont.congr (paste_left _ _)).union_of_isClosed (Y.cont.congr (paste_right h))
    X.closed Y.closed
  inj := by
    rintro x (hx|hx) y (hy|hy) he
    · exact (X.inj.congr (paste_left X Y).symm) hx hy he
    · exact h.identify hx hy (((paste_left X Y hx).symm.trans he).trans (paste_right h hy))
    · exact (h.identify hy hx (((paste_left X Y hy).symm.trans he.symm).trans (paste_right h hx))).symm
    exact (Y.inj.congr (paste_right h).symm) hx hy he

lemma weld_trace (h : X.Fits Y) (K : Set Space) :
    (weld h).trace K = X.trace K ∪ Y.trace K := by
  change paste X Y '' ((X.src ∪ Y.src) ∩ K) = _
  rw [union_inter_distrib_right,image_union,
    ((paste_left X Y).mono inter_subset_left).image_eq,
    ((paste_right h).mono inter_subset_left).image_eq]
  rfl

lemma weld_target (h : X.Fits Y) : (weld h).target = X.target ∪ Y.target := by
  change paste X Y '' (X.src ∪ Y.src) = _
  rw [image_union,(paste_left X Y).image_eq,(paste_right h).image_eq]
  rfl

lemma RigidSpot.weld (hx : X.RigidSpot) (h : X.Fits Y) : (Tile.weld h).RigidSpot := by
  obtain ⟨p,r,hr,E,sub,eq⟩ := hx
  exact ⟨p,r,hr,E,sub.trans subset_union_left,((paste_left X Y).mono sub).trans eq⟩

/-- Two children and the intervening annulus with any number of outings.
The incidence test for each child refers to that child and the connector
alone. In particular the second test does not assume a global embedding. -/
theorem Fits.attach (h : X.Fits Y) (l : X.Fits Z) (r : Y.Fits Z) : (weld h).Fits Z := by
  constructor
  · rintro x ⟨hx|hx,hz⟩
    · exact (paste_left _ _ hx).trans (l.agree ⟨hx,hz⟩)
    exact (paste_right h hx).trans (r.agree ⟨hx,hz⟩)
  change (weld h).target ∩ Z.target ⊆ (weld h).trace Z.src
  rw [weld_target,weld_trace,union_inter_distrib_right]
  exact union_subset_union l.meet r.meet

theorem weld_three (h : X.Fits Y) (l : X.Fits Z) (r : Y.Fits Z) (K : Set Space) :
    let U := weld (h.attach l r)
    U.src = X.src ∪ Y.src ∪ Z.src ∧ U.target = X.target ∪ Y.target ∪ Z.target ∧
    U.trace K = X.trace K ∪ Y.trace K ∪ Z.trace K ∧
    EqOn U.f X.f X.src ∧ EqOn U.f Y.f Y.src ∧ EqOn U.f Z.f Z.src := by
  exact ⟨rfl,by rw [weld_target,weld_target],by rw [weld_trace,weld_trace],
    ((paste_left (weld h) Z).mono subset_union_left).trans (paste_left _ _),
    ((paste_left (weld h) Z).mono subset_union_right).trans (paste_right h),
    paste_right (h.attach l r)⟩

#print axioms weld_three

end Tile
end Diao
end
