module

public import Diao.Turning

/-! The two children on the original projection sphere. Their new
windows are the reversed parallel disks and the enlarged whole holes. -/

@[expose] public section

open Set Function Topology Metric

noncomputable section
namespace Diao
open Surgery (Sphere)
open Paint.Radial (disk)

lemma Paint.Region.pull {A : Set Sphere} (m : Paint.Region A) (H : Sphere ≃ₜ Sphere) :
    Paint.Region (H ⁻¹' A) := by
  refine ⟨m.closed.preimage H.continuous,?_,?_⟩
  · rw [← preimage_compl,H.isConnected_preimage]; exact m.ext
  rw [← H.preimage_interior,H.isPreconnected_preimage]; exact m.con

namespace Material.Caps.Route

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} {R : C.Route q} {r : ℝ} {x : Sphere} {b c : Bool}

abbrev Keep (R : C.Route q) (b : Bool) := {j : R.Whole // R.side j = b}

namespace Slice
variable (L : R.Slice r)

def wide (j : R.Whole) := disk (C.k j) (2*L.t j)
def bridge (j : R.Whole) := L.wide j \ interior (L.A j)
def field := R.E.band (2*r) ∩ visible L.A
def child (b) := L.s.H ⁻¹' (R.E.beyond (2*r) b \ ⋃ j, interior (L.wide j))
def hole (b) : Option (R.Keep b) → Set Sphere
  | none => L.s.H ⁻¹' (interior (R.E.beyond (2*r) b))ᶜ
  | some j => L.s.H ⁻¹' L.wide j

lemma lifted (b) : L.child b ⊆ L.s.H ⁻¹' R.E.beyond (2*r) b := fun _ h => h.1

lemma doubled (j) : 0 < 2*L.t j := mul_pos two_pos (L.pos j)
lemma contains (j : R.Whole) : L.A j ⊆ L.wide j := by
  rw [L.round]; exact image_mono (closedBall_subset_closedBall (by linarith [L.pos j]))

lemma outer (j) : L.wide j ⊆ disk (C.k j) 1 := image_mono (closedBall_subset_closedBall (L.small j).le)
lemma outside (j) : L.wide j ⊆ p.Uᶜ := (image_mono (closedBall_subset_ball (L.small j))).trans (C.out j)

lemma deeper (j) : L.wide j ⊆ interior (R.E.beyond (2*r) (R.side j)) := by
  intro x m
  have a := L.away j m
  by_cases k : x ∈ range R.E.f
  · obtain ⟨z,rfl⟩ := k
    rw [R.E.further] at a ⊢; linarith [L.slim.pos]
  rw [R.E.inside,R.E.no_chart _ _ k] at a ⊢; exact a

lemma wide_apart : Pairwise fun i j => Disjoint (L.wide i) (L.wide j) := fun i j h =>
  (C.apart (Subtype.val_injective.ne h)).mono (L.outer i) (L.outer j)

lemma in_band (j : R.Fork) : L.A j ⊆ R.E.band r := by
  rw [L.split]
  rintro _ ⟨z,m,rfl⟩; exact ⟨Plot.wrap z,⟨m.1,trivial⟩,rfl⟩

include L in
lemma two : 0 < 2*r := mul_pos two_pos L.slim.pos

include L in
lemma apart (h : b ≠ c) : Disjoint (R.E.beyond (2*r) b) (R.E.beyond (2*r) c) := by
  cases b <;> cases c <;> first | exact R.E.disjoint L.two | exact (R.E.disjoint L.two).symm | contradiction

lemma different (m : x ∈ R.E.beyond (2*r) b) {j} (n : x ∈ L.wide j) : R.side j = b :=
  by_contra fun h => disjoint_left.mp (L.apart h) (interior_subset (L.deeper j n)) m

lemma separated (b) : Pairwise fun i j => Disjoint (L.hole b i) (L.hole b j) := by
  have a (j : R.Keep b) : Disjoint (L.hole b (some j)) (L.hole b none) := by
    apply Disjoint.preimage
    exact disjoint_left.mpr fun _ m n => n (j.property ▸ L.deeper _ m)
  rintro (_|i) (_|j) ne
  · contradiction
  · exact (a j).symm
  · exact a i
  exact (L.wide_apart (fun e => ne (congrArg some (Subtype.ext e)))).preimage _

private lemma reverse_side (T : Plot.Seam) (b : Bool) : interior (T.side b)ᶜ = T.side (!b) := by
  simpa only [Bool.not_not] using T.region (!b)

lemma inner_long (b) : interior (L.hole b none) = L.s.H ⁻¹' (R.E.beyond (2*r) b)ᶜ := by
  rw [hole,← L.s.H.preimage_interior,R.E.inside,reverse_side,Plot.Equator.beyond,compl_compl]

lemma long_room (b) : Paint.Region (L.hole b none) := by
  refine Paint.Region.pull ⟨isOpen_interior.isClosed_compl,?_,?_⟩ _
  · rw [compl_compl,R.E.inside]; exact ((R.E.level _).reg b).con
  rw [R.E.inside,reverse_side]
  exact ((R.E.level _).reg _).con.2

lemma long_rim (b) : frontier (L.hole b none) = L.s.H ⁻¹' frontier (R.E.beyond (2*r) b) := by
  rw [hole,← L.s.H.preimage_frontier,frontier_compl,R.E.inside,((R.E.level _).reg _).all
    (R.E.level _).jordan,R.E.on_rim,R.E.level_zero]

lemma holes (b) : (L.child b)ᶜ = ⋃ i, interior (L.hole b i) := by
  ext x
  change L.s.H x ∉ R.E.beyond (2*r) b \ ⋃ j, interior (L.wide j) ↔ _
  constructor
  · intro h
    by_cases m : L.s.H x ∈ R.E.beyond (2*r) b
    · obtain ⟨j,n⟩ := mem_iUnion.mp (by_contra fun k => h ⟨m,k⟩ : L.s.H x ∈ ⋃ j, interior (L.wide j))
      apply mem_iUnion.mpr
      refine ⟨some ⟨j,L.different m (interior_subset n)⟩,?_⟩
      rw [hole,← L.s.H.preimage_interior]; exact n
    exact mem_iUnion.mpr ⟨none,by rw [L.inner_long]; exact m⟩
  intro t h
  obtain ⟨_|j,k⟩ := mem_iUnion.mp t
  · rw [L.inner_long] at k; exact k h.1
  rw [hole,← L.s.H.preimage_interior] at k
  exact h.2 (mem_iUnion.mpr ⟨j.val,k⟩)

lemma split_off (m : x ∈ R.E.beyond (2*r) b) (j : R.Fork) : x ∉ L.A j := by
  intro n
  obtain ⟨z,⟨⟨u,v⟩,_⟩,rfl⟩ := L.in_band j n
  rw [R.E.past] at m
  cases b <;> simp [signed] at m <;> linarith [L.slim.pos]

lemma subset (b) : L.child b ⊆ p.U := by
  intro x m
  apply L.s.H.injective.mem_set_image.mp
  rw [L.s.cover]
  intro k
  obtain ⟨j,n⟩ := mem_iUnion.mp k
  by_cases w : C.pole j ∈ R.T.J
  · exact L.split_off m.1 ⟨j,w⟩ (interior_subset n)
  exact m.2 (mem_iUnion.mpr ⟨⟨j,w⟩,interior_mono (L.contains ⟨j,w⟩) n⟩)

lemma disjoint : Disjoint (L.child false) (L.child true) :=
  ((R.E.disjoint L.two).preimage _).mono (L.lifted _) (L.lifted _)

#print axioms holes

end Slice
end Material.Caps.Route
end Diao
end
