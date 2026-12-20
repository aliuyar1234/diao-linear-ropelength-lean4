module

public import Diao.Front

/-!
Pull the connector back into the common parameter space of a diagram.
`Source` is independent of the physical placement. It specifies which
points of the diagram map to which points of an abstract model. Its
image need not cover the part of the model away from the strands.
-/

@[expose] public section

open Set hiding center
open Topology Function
open scoped InnerProductSpace Classical

noncomputable section
namespace Diao

open Rack Gate

structure Source {A : Type} [TopologicalSpace A] (C : Set Space) (marks : Set A) where
  src : Set Space
  closed : IsClosed src
  read : src → A
  cont : Continuous read
  inj : Injective read
  ink : read '' {x | x.val ∈ C} = marks

variable {A : Type} [TopologicalSpace A] {C : Set Space} {marks : Set A}

namespace Source

variable (s : Source C marks) {f : A → Space} (h : IsClosedEmbedding f)

def tile : Tile where
  src := s.src
  f x := if hx : x ∈ s.src then f (s.read ⟨x,hx⟩) else 0
  closed := s.closed
  cont := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (h.continuous.comp s.cont).congr fun x => ?_
    simp [Set.domRestrict,x.property]
  inj := by
    intro x hx y hy e
    simp only [dite_eq_left hx,dite_eq_left hy] at e
    exact congrArg Subtype.val (s.inj (h.injective e))

theorem value (x) (hx : x ∈ s.src) : (s.tile h).f x = f (s.read ⟨x,hx⟩) := by
  simp only [tile,dite_eq_left hx]

theorem target : (s.tile h).target ⊆ range f := by
  rintro _ ⟨x,hx,rfl⟩; exact ⟨_,(s.value h x hx).symm⟩

theorem trace : (s.tile h).trace C = f '' marks := by
  conv_rhs => rw [← s.ink,image_image]
  ext y; constructor
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩; exact ⟨⟨x,hx⟩,hy,(s.value h x hx).symm⟩
  rintro ⟨x,hx,rfl⟩; exact ⟨x,⟨x.property,hx⟩,s.value h x x.property⟩

end Source

variable {D w G o δ : ℝ} {X : Type} [TopologicalSpace X] {s : Gate → Set X} {K : Set X}
  {r : ∀ g, Avenue D w g}

def midset (A : Set X) : Set (X × Depth) := (fun p => (p,center)) '' A

abbrev Runway (a : Avenue D w none) := (a.Ring × unitInterval) × Depth

def inkOn (a : Avenue D w none) := midset {q : a.Ring × unitInterval | a.lines q.1}

structure Outgoing (G : ℝ) (a : Avenue D w none) where
  route : Runway a → Space
  emb : IsClosedEmbedding route
  start : ∀ x u, route ((x,0),u) = a.endAt x u
  only : ∀ q, |route q 0| ≤ G → route q 2 ≤ 50*D → q.1.2 = 0
  up : Rise G a (range route) (route '' inkOn a)

namespace Outgoing

variable {a : Avenue D w none}

def empty (G) [IsEmpty a.Ring] : Outgoing G a where
  route _ := 0
  emb := continuous_const.isClosedEmbedding (fun x => isEmptyElim x.1.1)
  start x := isEmptyElim x
  only q := isEmptyElim q.1.1
  up := by
    rw [range_eq_empty,show inkOn a = ∅ from eq_empty_of_isEmpty _,image_empty]
    exact Rise.empty _ _ _ _

end Outgoing

structure Mounted (Y Z T : Tile) (C : Set Space) (o G δ : ℝ) : Prop where
  left : Y.Fits T
  right : Z.Fits T
  pipes : Pipes (T.trace C)
  neg : Inlet (Y.trace C) (T.trace C) (-ex) (-(o-G)) δ
  pos : Inlet (Z.trace C) (T.trace C) ex (o+G) δ

namespace Concourse

variable (c : Concourse s K r) (len : ∀ g, (r g).span = bankLength D w G g) (high : 1000*D ≤ G)
  (u : Outgoing G (r none))

abbrev CoreSource (C : Set Space) (s : Gate → Set X) (K : Set X) :=
  Source C (midset (Flanges.extend s K))

variable (f : CoreSource C s K) (q : Source C (inkOn (r none)))

/-- In the common source the overlap is exactly the foot of the outer
row. At that foot read the label on the already transported section. -/
structure Aligned : Prop where
  foot : ∀ x, (q.read x).1.2 = 0 → x.val ∈ f.src
  eq : ∀ x (hx : x ∈ f.src) (hy : x ∈ q.src), (q.read ⟨x,hy⟩).1.2 = 0 ∧
    c.mount.sew (f.read ⟨x,hx⟩) = (r none).endAt (q.read ⟨x,hy⟩).1.1 (q.read ⟨x,hy⟩).2

variable [CompactSpace X]

include len high in
theorem pastes (h : c.Aligned f q) : (f.tile c.embedded).Fits (q.tile u.emb) := by
  have eq : EqOn (f.tile c.embedded).f (q.tile u.emb).f (f.src ∩ q.src) := by
    rintro x ⟨hx,hy⟩
    obtain ⟨zero,same⟩ := h.eq x hx hy
    rw [f.value _ x hx,q.value _ x hy,same,← u.start,← zero]
  refine ⟨eq,?_⟩
  rintro _ ⟨hx,x,hx',rfl⟩
  have b := c.bounds len high _ (f.target _ hx)
  rw [q.value _ x hx'] at b
  have mem := h.foot ⟨x,hx'⟩ (u.only _ b.1 b.2.2.2)
  exact ⟨x,⟨mem,hx'⟩,eq ⟨mem,hx'⟩⟩

variable (h : c.Aligned f q)

def bridge (o : ℝ) : Tile := (Tile.weld (c.pastes len high u f q h)).move (shift o)

theorem reaches : (c.bridge len high u f q h o).target ⊆
    shift o '' (range c.mount.sew ∪ range u.route) := by
  rw [bridge,Tile.move_target,Tile.weld_target]
  exact image_mono (union_subset_union (f.target _) (q.target _))

theorem wires : (c.bridge len high u f q h o).trace C = shift o '' (c.wire ∪ u.route '' inkOn (r none)) := by
  rw [bridge,Tile.move_trace,Tile.weld_trace,f.trace,q.trace,midset,image_image]
  rfl

theorem secured : Pipes ((c.bridge len high u f q h o).trace C) := by
  rw [c.wires]; exact .rigid _ (c.upwards len high u.up)

theorem mount_bridge {Y Z : Tile} (small : δ ≤ 1/8)
    (free : Remote (Y.target ∪ Z.target) (shift o '' range u.route))
    (left : Flush Y (c.bridge len high u f q h o) C (-ex) (-(o-G)) δ
      (shift o '' (r (some false)).endMarks))
    (right : Flush Z (c.bridge len high u f q h o) C ex (o+G) δ
      (shift o '' (r (some true)).endMarks)) :
    Mounted Y Z (c.bridge len high u f q h o) C o G δ := by
  rw [← left_limit D G o] at left
  rw [← right_limit D G o] at right
  have target := c.reaches len high u f q h (o := o)
  have trace := c.wires len high u f q h (o := o)
  obtain ⟨l,il⟩ := c.weld_face len high small u.up target trace (g := some false) (Y := Y)
    (fun x hx => free x (.inl hx)) left
  obtain ⟨k,ik⟩ := c.weld_face len high small u.up target trace (g := some true) (Y := Z)
    (fun x hx => free x (.inr hx)) right
  rw [left_limit] at il
  rw [right_limit] at ik
  exact ⟨l,k,c.secured len high u f q h,il,ik⟩

end Concourse

#print axioms Source.trace
#print axioms Concourse.pastes
#print axioms Concourse.secured
#print axioms Concourse.mount_bridge

end Diao
end
