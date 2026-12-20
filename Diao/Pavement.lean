module

public import Diao.Flowers

/-!
Open stars and links for the actual mesh. The link assertion is proved
by gluing locally constant face labels on a punctured neighborhood of
the vertex. We use the same gluing principle on each side of a contour.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Plot.Net
open Surgery (Sphere)

variable {V : Type} [Finite V] (N : Net V) {x y : V} {z w : Sphere} {f g : N.Pane}

theorem uniform (tr : N.Triangulated) {C : Set Sphere} (c : IsPreconnected C) (t : N.Pane → Bit)
    (rule : ∀ z ∈ C, ∀ i j : N.Pane, z ∈ closure i.val → z ∈ closure j.val → t i = t j)
    (u : z ∈ C) (v : w ∈ C) (l : z ∈ closure f.val) (r : w ∈ closure g.val) : t f = t g := by
  let _ := N.finite tr
  let paint (p : Bit → Prop) := ⋃ i : {i : N.Pane // p (t i)}, closure i.val.val
  have cl (p) : IsClosed (paint p) := isClosed_iUnion_of_finite (fun _ => isClosed_closure)
  let a (b : Bit) := b = t f
  let b (d : Bit) := d ≠ t f
  have sub : C ⊆ paint a ∪ paint b := by
    intro q _
    obtain ⟨i,k⟩ := N.cover tr q
    by_cases h : t i = t f
    · exact .inl (mem_iUnion.mpr ⟨⟨i,h⟩,k⟩)
    exact .inr (mem_iUnion.mpr ⟨⟨i,h⟩,k⟩)
  by_contra ne
  obtain ⟨q,m,s,h⟩ := isPreconnected_closed_iff.mp c _ _ (cl a) (cl b) sub
    ⟨_,u,mem_iUnion.mpr ⟨⟨f,rfl⟩,l⟩⟩ ⟨_,v,mem_iUnion.mpr ⟨⟨g,Ne.symm ne⟩,r⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp s
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact j.property ((rule _ m _ _ hj hi).trans i.property)

theorem link (tr : N.Triangulated) (x : V) (t : N.Pane → Bit)
    (rule : ∀ y, N.g.Adj x y → ∀ i j, N.corner x i ∧ N.corner y i →
      N.corner x j ∧ N.corner y j → t i = t j) (f g) (hf : N.corner x f) (hg : N.corner x g) :
    t f = t g := by
  obtain ⟨U,nh,small,con⟩ := puncture (N.close_to x)
  have meet (i : N.Pane) (h : N.corner x i) : ∃ z ∈ U \ {N.p x}, z ∈ closure i.val := by
    obtain ⟨z,hz,k⟩ := mem_closure_iff_nhds.mp h U nh
    exact ⟨z,⟨hz,fun e => i.property.off k (e.symm ▸ N.vertex x)⟩,subset_closure k⟩
  obtain ⟨_,u,l⟩ := meet f hf
  obtain ⟨_,v,r⟩ := meet g hg
  refine N.uniform tr con.2 t ?_ u v l r
  intro z hz i j a b
  by_cases m : z ∈ N.ink
  · obtain ⟨y,e,k⟩ := small hz.1 hz.2 m
    exact rule y e _ _ (N.through_edge e k a) (N.through_edge e k b)
  exact congrArg t (N.same_pane a b m)

variable [Nonempty V]

def mesh (tr : N.Triangulated) : Mesh V N.Pane where
  graph := N.g
  conn := N.connected_graph tr
  a f := (tr f.property).choose
  b f := (tr f.property).choose_spec.choose
  c f := (tr f.property).choose_spec.choose_spec.choose
  ab f := (tr f.property).choose_spec.choose_spec.choose_spec.1
  bc f := (tr f.property).choose_spec.choose_spec.choose_spec.2.1
  ca f := (tr f.property).choose_spec.choose_spec.choose_spec.2.2.1

theorem incident (tr : N.Triangulated) (x : V) (f : N.Pane) :
    (N.mesh tr).incident x f ↔ N.corner x f := by
  rw [N.corner_iff,(tr f.property).choose_spec.choose_spec.choose_spec.2.2.2]
  exact (N.tri_pin ((N.mesh tr).ab f) ((N.mesh tr).bc f) ((N.mesh tr).ca f)).symm

theorem closed_mesh (tr : N.Triangulated) : (N.mesh tr).Closed := by
  constructor
  · intro x
    obtain ⟨f,h⟩ := N.cover tr (N.p x)
    exact ⟨_,(N.incident tr x f).mpr h⟩
  · intro x y e
    obtain ⟨f,g,ne,k⟩ := N.two tr e
    exact ⟨f,g,ne,fun i => by rw [Mesh.along,N.incident,N.incident,k]⟩
  intro x t k f g l r
  refine N.link tr x t ?_ f g ((N.incident tr _ _).mp l) ((N.incident tr _ _).mp r)
  exact fun y e i j u v => k y e i j (by rwa [Mesh.along,N.incident,N.incident])
    (by rwa [Mesh.along,N.incident,N.incident])

def stars (tr : N.Triangulated) : (N.mesh tr).Stars Sphere where
  star := N.star
  opened := N.star_open tr
  connected := N.star_connected tr
  full := N.star_cover tr
  meet := by
    intro x y a
    obtain ⟨f,_,_,k⟩ := N.two tr a
    obtain ⟨l,r⟩ := (k f).mpr (.inl rfl)
    obtain ⟨z,h⟩ := f.property.con.1
    exact ⟨z,N.star_in l h,N.star_in r h⟩
  face := by
    intro z i j k a b c
    obtain ⟨f,h⟩ := N.cover tr z
    exact ⟨f,(N.incident tr _ _).mpr (a _ h),(N.incident tr _ _).mpr (b _ h),
      (N.incident tr _ _).mpr (c _ h)⟩

theorem extend [Fintype V] (n : 3 ≤ Fintype.card V) :
    ∃ M : Net V, N.Keeps M ∧ ∃ t : M.Triangulated, Finite M.Pane ∧ (M.mesh t).Closed ∧
      Nonempty ((M.mesh t).Stars Sphere) := by
  obtain ⟨M,k,h⟩ := N.complete
  have t : M.Triangulated := M.triangular n h
  exact ⟨_,k,t,M.finite t,M.closed_mesh t,⟨M.stars t⟩⟩

#print axioms uniform
#print axioms link
#print axioms closed_mesh
#print axioms stars
#print axioms extend

end Diao.Plot.Net
end
