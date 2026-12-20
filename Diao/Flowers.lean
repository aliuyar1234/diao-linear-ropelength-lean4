module

public import Diao.Panes

/-! Open vertex stars and the connectivity of the embedded graph. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Plot.Net
open Surgery (Sphere)

variable {V : Type} (N : Net V) {x y : V} {z : Sphere} {f g : N.Pane}

def star (x : V) := {z | ∀ f : N.Pane, z ∈ closure f.val → N.corner x f}

lemma center (x : V) : N.p x ∈ N.star x := fun _ h => h

lemma same_pane (l : z ∈ closure f.val) (r : z ∈ closure g.val) (off : z ∉ N.ink) : f = g := by
  have inside (u : N.Pane) (m : z ∈ closure u.val) : z ∈ u.val :=
    by_contra fun h => off (u.property.surround ((u.property.op.frontier_eq).symm.subset ⟨m,h⟩))
  exact Subtype.ext (f.property.eq g.property ⟨_,inside _ l,inside _ r⟩)

lemma star_in (c : N.corner x f) : f.val ⊆ N.star x := by
  intro z hz g k
  rw [← N.same_pane (subset_closure hz) k (f.property.off hz)]
  exact c

variable [Finite V]

lemma star_open (tr : N.Triangulated) (x : V) : IsOpen (N.star x) := by
  let _ := N.finite tr
  have h : (N.star x)ᶜ = ⋃ f : {f : N.Pane // ¬N.corner x f}, closure f.val.val := by
    ext z
    simp [star]; grind
  rw [← isClosed_compl_iff,h]
  exact isClosed_iUnion_of_finite fun _ => isClosed_closure

lemma star_connected (tr : N.Triangulated) (x : V) : IsConnected (N.star x) := by
  refine ⟨⟨_,N.center x⟩,isPreconnected_of_forall (N.p x) ?_⟩
  intro z u
  obtain ⟨f,m⟩ := N.cover tr z
  have c := u f m
  exact ⟨N.star x ∩ closure f.val,inter_subset_left,⟨N.center x,c⟩,⟨u,m⟩,
    f.property.con.2.subset_closure (subset_inter (N.star_in c) subset_closure) inter_subset_right⟩

lemma star_cover (tr : N.Triangulated) (z : Sphere) : ∃ x, z ∈ N.star x := by
  by_cases mem : z ∈ N.ink
  · rcases N.where_ink mem with ⟨x,rfl⟩|⟨x,y,e,h⟩
    · exact ⟨_,N.center x⟩
    exact ⟨x,fun _ k => (N.through_edge e h k).1⟩
  obtain ⟨_,u,m⟩ := through N.closed mem
  obtain ⟨x,y,t,a,b,c,bd⟩ := tr u
  have k : N.corner x ⟨_,u⟩ := (N.corner_iff _ _).mpr (bd.symm.subset (.inl (N.ends a).1))
  exact ⟨x,N.star_in k m⟩

lemma reach (tr : N.Triangulated) (m : (N.star x ∩ N.star y).Nonempty) : N.g.Reachable x y := by
  obtain ⟨z,u,v⟩ := m
  obtain ⟨_,h⟩ := N.cover tr z
  rcases eq_or_ne x y with rfl|ne
  · exact .rfl
  exact (N.corners_adj tr (u _ h) (v _ h) ne).reachable

theorem connected_graph [Nonempty V] (tr : N.Triangulated) : N.g.Connected := by
  constructor
  intro x y
  have eq : (⋃ i, N.star i) = univ := eq_univ_of_forall (fun z => mem_iUnion.mpr (N.star_cover tr z))
  have c : IsPreconnected (⋃ i, N.star i) := by rw [eq]; exact (connected (N.p x)).2
  have chain := c.transGen_of_iUnion (N.star_open tr) x y ⟨_,N.center x⟩ ⟨_,N.center y⟩
  induction chain with
  | single m => exact N.reach tr m
  | tail _ m ih => exact ih.trans (N.reach tr m)

#print axioms star_connected
#print axioms connected_graph

end Diao.Plot.Net
end
