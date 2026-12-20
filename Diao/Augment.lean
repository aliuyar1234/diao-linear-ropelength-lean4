module

public import Diao.Ink

/-! Maximize over the finite set of graphs, not over their embeddings. -/

@[expose] public section

open Set Function
open scoped Classical

noncomputable section
namespace Diao.Plot.Net
open Surgery (Sphere)

variable {V : Type} {M N P : Net V} {x y : V} {U : Set Sphere}

structure Keeps (N M : Net V) : Prop where
  pins : M.p = N.p
  sub : N.g ≤ M.g
  same : ∀ e ∈ N.g.edgeSet, M.line e = N.line e

theorem Keeps.trans (h : N.Keeps M) (k : M.Keeps P) : N.Keeps P :=
  ⟨k.pins.trans h.pins,h.sub.trans k.sub,fun e he =>
    (k.same e ((SimpleGraph.edgeSet_mono h.sub) he)).trans (h.same e he)⟩

private theorem augment (ne : x ≠ y) (fresh : ¬N.g.Adj x y)
    {L} (edge : Edge (N.p x) (N.p y) L) (sub : L ⊆ insert (N.p x) (insert (N.p y) N.inkᶜ)) :
    ∃ M, N.Keeps M ∧ M.g.Adj x y := by
  let G : SimpleGraph V := {
    Adj i j := s(i,j) = s(x,y) ∨ N.g.Adj i j
    symm := ⟨fun _ _ a => a.imp (fun h => Sym2.eq_swap.trans h) SimpleGraph.Adj.symm⟩
    loopless := ⟨by
      rintro i (e|h)
      · rw [Sym2.eq_iff] at e; grind
      exact h.ne rfl⟩ }
  let l (e : Sym2 V) := if e = s(x,y) then L else N.line e
  have old (e) (m : e ∈ N.g.edgeSet) : l e = N.line e :=
    ite_eq_right (fun a : e = s(x,y) => fresh (N.g.mem_edgeSet.mp (a ▸ m)))
  have cases {e} (m : e ∈ G.edgeSet) (z : Sphere) (k : z ∈ l e) (out : z ∉ range N.p) :
      (e = s(x,y) ∧ z ∉ N.ink) ∨ (e ∈ N.g.edgeSet ∧ z ∈ N.line e) := by
    have or : e = s(x,y) ∨ e ∈ N.g.edgeSet := by
      induction e using Sym2.inductionOn with | mk i j => exact m
    rcases or with rfl|t
    · rw [show l s(x,y) = L from ite_eq_left rfl] at k
      exact .inl ⟨rfl,((sub k).resolve_left (fun e => out ⟨x,e.symm⟩)).resolve_left
        (fun e => out ⟨y,e.symm⟩)⟩
    exact .inr ⟨t,(old e t).subset k⟩
  refine ⟨⟨G,N.p,N.inj,l,?_,?_,?_⟩,⟨rfl,fun _ _ a => .inr a,old⟩,.inl rfl⟩
  · rintro i j (eq|a)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simpa [l] using edge
      rw [eq,show l _ = L from ite_eq_left rfl]
      exact edge.rev
    rw [old _ a]; exact N.arc a
  · rintro i j k (eq|a) m
    · rw [eq,show l _ = L from ite_eq_left rfl] at m
      have h : k = x ∨ k = y := (sub m).imp (fun e => N.inj e) (fun n => N.inj (n.resolve_right
        (fun o => o (N.vertex k))))
      rw [Sym2.eq_iff] at eq; grind
    exact N.pins a ((old _ a).subset m)
  intro a b z u v out f g
  rcases cases u z f out with ⟨rfl,s⟩|⟨ha,k⟩ <;> rcases cases v z g out with ⟨rfl,t⟩|⟨hb,h⟩
  · rfl
  · exact (s (N.subset hb h)).elim
  · exact (t (N.subset ha k)).elim
  exact N.unique ha hb out k h

/-- The vertices on each complementary region form a clique. -/
def Full (N : Net V) : Prop := ∀ {U}, Region N.ink U → ∀ {x y},
  N.p x ∈ frontier U → N.p y ∈ frontier U → x ≠ y → N.g.Adj x y

theorem complete [Finite V] (N : Net V) : ∃ M, N.Keeps M ∧ M.Full := by
  let s := {g | ∃ M, N.Keeps M ∧ M.g = g}
  have ne : s.Nonempty := ⟨_,N,⟨rfl,le_rfl,fun _ _ => rfl⟩,rfl⟩
  obtain ⟨_,⟨M,h,rfl⟩,max⟩ := s.toFinite.exists_maximal ne
  refine ⟨M,h,?_⟩
  intro U u x y hx hy ne
  by_contra fresh
  obtain ⟨_,l,k⟩ := Entry.join u.op u.con.2 (M.entry u hx) (M.entry u hy)
    (fun m => u.off m (M.vertex x)) (fun m => u.off m (M.vertex y)) (M.inj.ne ne)
  obtain ⟨P,g,a⟩ := augment ne fresh l (k.trans (insert_subset_insert (insert_subset_insert u.off)))
  exact fresh (max ⟨P,h.trans g,rfl⟩ g.sub a)

#print axioms complete

end Diao.Plot.Net
end
