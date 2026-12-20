module

public import Diao.Shore
public import Diao.Nerve

/-! Finite drawings on the sphere. Old edges are fixed pointwise as sets. -/

@[expose] public section

open Set Function Topology
open scoped Classical

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)

structure Net (V : Type) where
  g : SimpleGraph V
  p : V → Sphere
  inj : Injective p
  line : Sym2 V → Set Sphere
  arc : ∀ {x y}, g.Adj x y → Edge (p x) (p y) (line s(x,y))
  pins : ∀ {x y z}, g.Adj x y → p z ∈ line s(x,y) → z = x ∨ z = y
  unique : ∀ {a b z}, a ∈ g.edgeSet → b ∈ g.edgeSet → z ∉ range p →
    z ∈ line a → z ∈ line b → a = b

namespace Net
variable {V : Type} (N : Net V) {x y : V} {s : Set (Sym2 V)} {z : Sphere}

def union (N : Net V) (s : Set (Sym2 V)) := ⋃ e : s, N.line e

def ink := range N.p ∪ N.union N.g.edgeSet

def interiorEdge (x y : V) := N.line s(x,y) \ {N.p x,N.p y}

lemma mem_union : z ∈ N.union s ↔ ∃ e ∈ s, z ∈ N.line e := by
  simp [union]

lemma vertex (x : V) : N.p x ∈ N.ink := .inl (mem_range_self x)

lemma subset {e} (a : e ∈ N.g.edgeSet) : N.line e ⊆ N.ink :=
  fun _ h => .inr (N.mem_union.mpr ⟨_,a,h⟩)

lemma sub (a : N.g.Adj x y) : N.line s(x,y) ⊆ N.ink := N.subset a

lemma ends (a : N.g.Adj x y) : N.p x ∈ N.line s(x,y) ∧ N.p y ∈ N.line s(x,y) := (N.arc a).ends_mem

lemma flip (x y : V) : N.interiorEdge x y = N.interiorEdge y x := by
  rw [interiorEdge,interiorEdge,Sym2.eq_swap,pair_comm]

lemma clean (a : N.g.Adj x y) (h : z ∈ N.interiorEdge x y) : z ∉ range N.p := by
  rintro ⟨i,rfl⟩
  rcases N.pins a h.1 with rfl|rfl <;> exact h.2 (by simp)

lemma where_ink (m : z ∈ N.ink) : z ∈ range N.p ∨ ∃ x y, N.g.Adj x y ∧ z ∈ N.interiorEdge x y := by
  apply or_iff_not_imp_left.mpr
  intro out
  obtain ⟨e,a,b⟩ := N.mem_union.mp (m.resolve_left out)
  induction e using Sym2.inductionOn with
  | mk x y => exact ⟨x,y,a,b,fun h => out (h.elim (fun k => ⟨x,k.symm⟩) (fun k => ⟨y,k.symm⟩))⟩

variable [Finite V]

theorem closed_union (sub : s ⊆ N.g.edgeSet) : IsClosed (N.union s) := by
  apply isClosed_iUnion_of_finite
  rintro ⟨e,h⟩
  change IsClosed (N.line e)
  induction e using Sym2.inductionOn with
  | mk x y => exact (N.arc (N.g.mem_edgeSet.mp (sub h))).closed

theorem closed : IsClosed N.ink :=
  (finite_range _).isClosed.union (N.closed_union Subset.rfl)

theorem closed_off (a : N.g.Adj x y) : IsClosed (N.ink \ N.interiorEdge x y) := by
  suffices N.ink \ N.interiorEdge x y = range N.p ∪ N.union (N.g.edgeSet \ {s(x,y)}) by
    rw [this]; exact (finite_range _).isClosed.union (N.closed_union sdiff_subset)
  ext z
  constructor
  · rintro ⟨m,h⟩
    apply or_iff_not_imp_left.mpr
    intro out
    obtain ⟨e,u,v⟩ := N.mem_union.mp (m.resolve_left out)
    refine N.mem_union.mpr ⟨e,⟨u,?_⟩,v⟩
    rintro rfl
    exact h ⟨v,fun k => out (k.elim (fun l => ⟨x,l.symm⟩) (fun l => ⟨y,l.symm⟩))⟩
  rintro (h|h)
  · exact ⟨.inl h,fun k => N.clean a k h⟩
  obtain ⟨e,⟨u,v⟩,m⟩ := N.mem_union.mp h
  exact ⟨N.subset u m,fun k => v (N.unique u a (N.clean a k) m k.1)⟩

lemma touch {U} (u : Region N.ink U) (a : N.g.Adj x y) (m : z ∈ N.interiorEdge x y)
    (h : z ∈ closure U) : Entry U (N.p x) ∧ N.line s(x,y) ⊆ frontier U :=
  (N.arc a).touches (N.sub a) (N.closed_off a) u m h

theorem close_to (x : V) : ∀ᶠ z in 𝓝 (N.p x), z ≠ N.p x → z ∈ N.ink →
    ∃ y, N.g.Adj x y ∧ z ∈ N.interiorEdge x y := by
  let s := {e ∈ N.g.edgeSet | N.p x ∉ N.line e}
  have cl := (show (range N.p \ {N.p x}).Finite from (finite_range _).sdiff).isClosed.union
    (N.closed_union (s := s) (fun _ m => m.1))
  have out : N.p x ∉ (range N.p \ {N.p x}) ∪ N.union s := by
    rintro (m|m)
    · exact m.2 rfl
    obtain ⟨_,k,l⟩ := N.mem_union.mp m
    exact k.2 l
  apply Filter.mem_of_superset (cl.isOpen_compl.mem_nhds out)
  intro z hz ne m
  rcases N.where_ink m with v|⟨a,b,k,l⟩
  · exact (hz (.inl ⟨v,ne⟩)).elim
  have hit : N.p x ∈ N.line s(a,b) := by_contra fun h =>
    hz (.inr (N.mem_union.mpr ⟨_,⟨k,h⟩,l.1⟩))
  rcases N.pins k hit with rfl|rfl
  · exact ⟨_,k,l⟩
  exact ⟨_,k.symm,(N.flip _ _).subset l⟩

theorem entry {U} (u : Region N.ink U) (h : N.p x ∈ frontier U) : Entry U (N.p x) := by
  by_cases t : ∃ y z, N.g.Adj x y ∧ z ∈ N.interiorEdge x y ∧ z ∈ frontier U
  · obtain ⟨_,_,a,m,k⟩ := t
    exact (N.touch u a m k.1).1
  apply u.single h
  filter_upwards [N.close_to x] with z hz
  apply or_iff_not_imp_left.mpr
  intro ne m
  obtain ⟨_,k,l⟩ := hz ne (u.surround m)
  exact t ⟨_,_,k,l,m⟩

#print axioms entry

end Net
end Diao.Plot
end
