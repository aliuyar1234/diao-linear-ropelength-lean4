module

public import Diao.Trio

/-! Each edge of a triangulation has two faces, even for a graph on just three vertices. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Plot.Net
open Surgery (Sphere)

variable {V : Type} (N : Net V) {x y : V} {t : Sphere}

abbrev Pane := {U // Region N.ink U}

def corner (x : V) (f : N.Pane) := N.p x ∈ closure f.val

lemma corner_iff (x : V) (f : N.Pane) : N.corner x f ↔ N.p x ∈ frontier f.val :=
  ⟨f.property.bd (N.vertex x),fun h => h.1⟩

lemma both (tr : N.Triangulated) (a : N.g.Adj x y) (f : N.Pane) :
    N.corner x f ∧ N.corner y f ↔ N.line s(x,y) ⊆ frontier f.val := by
  rw [N.corner_iff,N.corner_iff]
  refine ⟨?_,fun h => ⟨h (N.ends a).1,h (N.ends a).2⟩⟩
  obtain ⟨i,j,k,b,c,d,eq⟩ := tr f.property
  rw [eq,N.tri_pin b c d,N.tri_pin b c d]
  exact fun h => N.ends_tri a h.1 h.2

lemma corners_adj (tr : N.Triangulated) {f : N.Pane} (hx : N.corner x f) (hy : N.corner y f)
    (ne : x ≠ y) : N.g.Adj x y := by
  obtain ⟨i,j,k,a,b,c,eq⟩ := tr f.property
  rw [N.corner_iff,eq,N.tri_pin a b c] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | contradiction | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm

variable [Finite V]

lemma through_edge (a : N.g.Adj x y) (m : t ∈ N.interiorEdge x y) {f : N.Pane}
    (h : t ∈ closure f.val) : N.corner x f ∧ N.corner y f := by
  have k := (N.touch f.property a m h).2
  exact ⟨(k (N.ends a).1).1,(k (N.ends a).2).1⟩

theorem two (tr : N.Triangulated) (a : N.g.Adj x y) :
    ∃ f g : N.Pane, f ≠ g ∧ ∀ i, N.corner x i ∧ N.corner y i ↔ i = f ∨ i = g := by
  obtain ⟨A,B,l,r,near⟩ := (N.arc a).banks (N.sub a) (N.closed_off a)
  obtain ⟨U,u,m⟩ := around N.closed l.con l.off
  obtain ⟨W,w,k⟩ := around N.closed r.con r.off
  obtain ⟨z,t⟩ := (N.arc a).inner
  have lu := (l.touches (N.sub a) u m).2
  have rw' := (r.touches (N.sub a) w k).2
  refine ⟨⟨_,u⟩,⟨_,w⟩,?_,fun i => (N.both tr a i).trans ⟨fun sub => ?_,?_⟩⟩
  · intro same
    have eq : U = W := congrArg Subtype.val same
    obtain ⟨i,j,h,b,c,d,bd⟩ := tr u
    have curve := N.jordan b c d
    rw [← bd] at curve
    obtain ⟨Z,v,e,away⟩ := opposite curve u.con (u.off.trans (compl_subset_compl.mpr u.surround))
    have side := by_bank l r (near _ t) v.op (v.surround.trans u.surround)
      (v.off.trans (compl_subset_compl.mpr lu)) (e.symm.subset (lu t.1)).1
    rcases side with p|p
    · exact disjoint_left.mp away (m l.con.1.choose_spec) (p l.con.1.choose_spec)
    rw [← eq] at k
    exact disjoint_left.mp away (k r.con.1.choose_spec) (p r.con.1.choose_spec)
  · rcases by_bank l r (near _ t) i.property.op i.property.surround
      (i.property.off.trans (compl_subset_compl.mpr (N.sub a))) (sub t.1).1 with p|p
    · exact .inl (Subtype.ext (i.property.eq u ⟨_,p l.con.1.choose_spec,m l.con.1.choose_spec⟩))
    exact .inr (Subtype.ext (i.property.eq w ⟨_,p r.con.1.choose_spec,k r.con.1.choose_spec⟩))
  rintro (rfl|rfl)
  · exact lu
  exact rw'

theorem finite (tr : N.Triangulated) : Finite N.Pane := by
  let s (x y : V) := {f : N.Pane | N.g.Adj x y ∧ N.corner x f ∧ N.corner y f}
  have sm (x y) : (s x y).Finite := by
    by_cases a : N.g.Adj x y
    · obtain ⟨f,g,_,h⟩ := N.two tr a
      exact ((finite_singleton g).insert f).subset fun i m => (h i).mp m.2
    exact finite_empty.subset fun _ m => (a m.1).elim
  apply finite_univ_iff.mp
  refine (finite_iUnion fun x => finite_iUnion (sm x)).subset ?_
  intro f _
  obtain ⟨x,y,z,a,b,c,bd⟩ := tr f.property
  refine mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨y,a,(N.both tr a f).mpr ?_⟩⟩
  rw [bd]; exact subset_union_left

theorem dense : Dense N.inkᶜ := by
  intro z
  apply closure_minimal (s := (range N.p)ᶜ) _ isClosed_closure (dense_off (finite_range N.p) z)
  intro t off
  by_cases m : t ∈ N.ink
  · obtain ⟨x,y,a,k⟩ := (N.where_ink m).resolve_left off
    obtain ⟨A,_,p,_⟩ := (N.arc a).banks (N.sub a) (N.closed_off a)
    exact closure_mono p.off (p.limit k.1)
  exact subset_closure m

theorem cover (tr : N.Triangulated) (z : Sphere) : ∃ f : N.Pane, z ∈ closure f.val := by
  let _ := N.finite tr
  have sub : N.inkᶜ ⊆ ⋃ f : N.Pane, f.val := by
    intro t off
    obtain ⟨_,u,h⟩ := through N.closed off
    exact mem_iUnion.mpr ⟨⟨_,u⟩,h⟩
  have k := closure_mono sub (N.dense z)
  rw [closure_iUnion_of_finite] at k
  exact mem_iUnion.mp k

#print axioms two
#print axioms finite
#print axioms cover

end Diao.Plot.Net
end
