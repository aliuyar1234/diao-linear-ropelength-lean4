module

public import Diao.Pavement
public import Diao.Contour

/-! Read a face colouring on the sphere, including uncut vertices and edge interiors. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Plot.Net
open Surgery (Sphere)

variable {V : Type} (N : Net V) {x y : V} {z : Sphere} {t : N.Pane → Bit} {b : Bit}

def side (t : N.Pane → Bit) (b : Bit) := {z | ∀ i : N.Pane, z ∈ closure i.val → t i = b}

lemma dye {f : N.Pane} (hz : z ∈ f.val) : z ∈ N.side t b ↔ t f = b := by
  refine ⟨fun h => h f (subset_closure hz),fun e i m => ?_⟩
  rw [N.same_pane m (subset_closure hz) (f.property.off hz)]; exact e

variable [Finite V] [Nonempty V] {tr : N.Triangulated}

theorem vertex_side (tr : N.Triangulated) : N.p x ∈ N.side t b ↔ x ∈ (N.mesh tr).inside t b := by
  unfold Mesh.inside
  simp only [mem_ofPred_eq,N.incident]; rfl

omit [Nonempty V] in
lemma clash (tr : N.Triangulated) {d} (h : z ∈ N.side t b) (k : z ∈ N.side t d) : b = d := by
  obtain ⟨f,m⟩ := N.cover tr z
  exact (h f m).symm.trans (k f m)

variable [Fintype N.Pane] (c : (N.mesh tr).Contour t)
include c

theorem cut_edge (a : N.g.Adj x y) : s(x,y) ∈ c.walk.edges ↔
    ∃ f g : N.Pane, N.line s(x,y) ⊆ frontier f.val ∧ N.line s(x,y) ⊆ frontier g.val ∧ t f ≠ t g := by
  obtain ⟨i,j,d,k⟩ := (N.closed_mesh tr).two a
  have test (f : N.Pane) : N.line s(x,y) ⊆ frontier f.val ↔ f = i ∨ f = j := by
    rw [← k,Mesh.along,N.incident,N.incident,N.both tr a]
  rw [← c.support,(N.mesh tr).across a.ne d k,Ne,bit_add]
  refine ⟨fun ne => ⟨i,j,(test _).mpr (.inl rfl),(test _).mpr (.inr rfl),ne⟩,?_⟩
  rintro ⟨f,g,l,r,diff⟩ e
  apply diff
  rcases (test _).mp l with rfl|rfl <;> rcases (test _).mp r with rfl|rfl <;> simp_all only

lemma away (h : z ∈ N.side t b) : z ∉ N.rail c.walk := by
  intro hz
  obtain ⟨e,m,k⟩ := (N.on_rail _).mp hz
  induction e using Sym2.inductionOn with
  | mk i j =>
    obtain ⟨_,_,u,v,d⟩ := (N.cut_edge c (c.walk.adj_of_mem_edges m)).mp m
    exact d ((h _ (u k).1).trans (h _ (v k).1).symm)

lemma uncut (off : z ∉ N.rail c.walk) (i j : N.Pane) (l : z ∈ closure i.val)
    (r : z ∈ closure j.val) : t i = t j := by
  by_cases m : z ∈ N.ink
  · rcases N.where_ink m with ⟨x,rfl⟩|⟨x,y,e,k⟩
    · refine (N.closed_mesh tr).around ?_ i j ((N.incident tr x i).mpr l) ((N.incident tr x j).mpr r)
      intro y a
      by_contra ne
      exact off ((N.on_rail _).mpr ⟨_,(c.support x y).mp ne,(N.ends a).1⟩)
    exact by_contra fun d => off ((N.rail_inner _ e k).mpr ((N.cut_edge c e).mpr
      ⟨i,j,(N.touch i.property e k l).2,(N.touch j.property e k r).2,d⟩))
  exact congrArg t (N.same_pane l r m)

lemma pure_side {U} (h : Region (N.rail c.walk) U) : ∃ b, U ⊆ N.side t b := by
  obtain ⟨z,hz⟩ := h.con.1
  obtain ⟨i,hi⟩ := N.cover tr z
  exact ⟨t i,fun _ m j k => N.uniform tr h.con.2 t (fun _ u => N.uncut c (h.off u)) m hz k hi⟩

theorem colour {U W} (h : Shores (N.rail c.walk) U W) :
    (N.side t 0 = U ∧ N.side t 1 = W) ∨ (N.side t 0 = W ∧ N.side t 1 = U) := by
  obtain ⟨b,l⟩ := N.pure_side c h.left
  obtain ⟨d,r⟩ := N.pure_side c h.right
  have diff : b ≠ d := by
    rintro rfl
    have all (i : N.Pane) : t i = b := by
      obtain ⟨z,k⟩ := i.property.con.1
      have m := h.full (fun bad => i.property.off k (N.rail_sub _ bad))
      exact (N.dye k).mp (m.elim (fun a => l a) (fun a => r a))
    have mem := SimpleGraph.Walk.mk_start_snd_mem_edges c.simple.not_nil
    obtain ⟨i,j,_,_,ne⟩ := (N.cut_edge c (c.walk.adj_of_mem_edges mem)).mp mem
    exact ne ((all i).trans (all j).symm)
  have u : N.side t b = U := subset_antisymm (fun _ m => (h.full (N.away c m)).resolve_right
    (fun k => diff (N.clash tr m (r k)))) l
  have v : N.side t d = W := subset_antisymm (fun _ m => (h.full (N.away c m)).resolve_left
    (fun k => diff (N.clash tr (l k) m))) r
  rcases bit_cases b with rfl|rfl <;> rcases bit_cases d with rfl|rfl <;>
    first | contradiction | exact .inl ⟨u,v⟩ | exact .inr ⟨v,u⟩

theorem walls : Shores (N.rail c.walk) (N.side t 0) (N.side t 1) := by
  have h := N.loop c.walk c.simple
  obtain ⟨x,m⟩ := outside h
  obtain ⟨U,W,s,_⟩ := shores h m
  rcases N.colour c s with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact s
  exact ⟨s.right,s.left,s.second,s.first,s.apart.symm,by rw [union_comm]; exact s.full⟩

theorem on_wall : N.p x ∈ N.rail c.walk ↔ x ∈ (N.mesh tr).belt t := by
  rw [Mesh.belt,mem_compl_iff,Set.mem_union,← N.vertex_side tr,← N.vertex_side tr]
  exact ⟨fun m h => h.elim (fun u => N.away c u m) (fun u => N.away c u m),
    fun h => by_contra fun off => h ((N.walls c).full off)⟩

#print axioms walls
#print axioms on_wall

end Diao.Plot.Net
end
