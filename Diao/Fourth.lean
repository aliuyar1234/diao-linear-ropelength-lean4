module

public import Diao.Rail

/-!
Four vertices cannot all lie on the frontier of one face in a full
drawing. Along a boundary edge the two triangles with different third
vertices would have disjoint opposite sides, each missing the face.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)

theorem Edge.half {x y : Sphere} {L} (e : Edge x y L) : IsPreconnected (L \ {y}) := by
  obtain ⟨a,_,i,_,_,rfl⟩ := e
  have eq : range a \ {y} = a '' Ico 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨t,rfl⟩,k⟩
      exact ⟨t,⟨bot_le,lt_of_le_of_ne le_top (fun h => k ((congrArg a h).trans a.target))⟩,rfl⟩
    rintro ⟨t,m,rfl⟩
    exact ⟨mem_range_self _,fun h => m.2.ne (i (h.trans a.target.symm))⟩
  rw [eq]
  exact isPreconnected_Ico.image _ a.continuous.continuousOn

namespace Net

variable {V : Type} (N : Net V) {x y z w i j : V} {U W H : Set Sphere}

lemma tri_sub (a : N.g.Adj x y) (b : N.g.Adj y z) (c : N.g.Adj z x) : N.tri x y z ⊆ N.ink :=
  union_subset (N.sub a) (union_subset (N.sub b) (N.sub c))

lemma tri_pin (a : N.g.Adj x y) (b : N.g.Adj y z) (c : N.g.Adj z x) :
    N.p w ∈ N.tri x y z ↔ w = x ∨ w = y ∨ w = z := by
  constructor
  · rintro (m|m|m)
    · exact (N.pins a m).imp_right Or.inl
    · exact .inr (N.pins b m)
    exact (N.pins c m).symm.imp_right Or.inr
  rintro (rfl|rfl|rfl)
  · exact .inl (N.ends a).1
  · exact .inl (N.ends a).2
  exact .inr (.inl (N.ends b).2)

lemma tri_interior (a : N.g.Adj x y) (b : N.g.Adj y z) (c : N.g.Adj z x)
    (e : N.g.Adj i j) {t} (m : t ∈ N.interiorEdge i j) (k : t ∈ N.tri x y z) :
    N.line s(i,j) ⊆ N.tri x y z := by
  rcases k with k|k|k
  · rw [N.unique e a (N.clean e m) m.1 k]; exact subset_union_left
  · rw [N.unique e b (N.clean e m) m.1 k]; exact subset_union_left.trans subset_union_right
  rw [N.unique e c (N.clean e m) m.1 k]; exact subset_union_right.trans subset_union_right

private lemma spare_line (a : N.g.Adj x y) (b : N.g.Adj y z) (c : N.g.Adj z x)
    (r : Region (N.tri x y z) U) (e : N.g.Adj w i) (out : N.p w ∉ N.tri x y z)
    (start : N.p w ∉ U) (stop : N.p i ∉ U) : N.line s(w,i) ⊆ Uᶜ := by
  have off : N.line s(w,i) \ {N.p i} ⊆ (N.tri x y z)ᶜ := by
    rintro t ⟨m,n⟩ k
    exact out (N.tri_interior a b c e ⟨m,fun h => out ((h.resolve_right n) ▸ k)⟩ k (N.ends e).1)
  intro t m k
  have n : t ≠ N.p i := fun h => stop (h ▸ k)
  exact start (r.absorb (N.arc e).half off ⟨t,⟨m,n⟩,k⟩ ⟨(N.ends e).1,N.inj.ne e.ne⟩)

private theorem apart (a : N.g.Adj x y) (b : N.g.Adj y z) (c : N.g.Adj z x)
    (d : N.g.Adj y w) (f : N.g.Adj w x) (ne : w ≠ z)
    (r : Region (N.tri x y z) U) (s : Region (N.tri x y w) H) (g : frontier H = N.tri x y w)
    (miss : N.p w ∉ U) (miss' : N.p z ∉ H) : Disjoint U H := by
  have out : N.p w ∉ N.tri x y z := fun m => by
    rcases (N.tri_pin a b c).mp m with h|h|h
    · exact f.ne h
    · exact d.ne h.symm
    exact ne h
  have l : N.line s(y,w) ⊆ Uᶜ := by
    rw [Sym2.eq_swap]
    exact N.spare_line a b c r d.symm out miss (fun h => r.off h (.inl (N.ends a).2))
  have k := N.spare_line a b c r f out miss (fun h => r.off h (.inl (N.ends a).1))
  have off : U ⊆ (N.tri x y w)ᶜ := by
    rintro t ht (m|m|m)
    · exact r.off ht (.inl m)
    · exact l m ht
    exact k m ht
  apply disjoint_left.mpr
  intro t ht h
  have sub := s.absorb r.con.2 off ⟨t,ht,h⟩
  have absent : N.p z ∉ N.tri x y w := fun m => by
    rcases (N.tri_pin a d f).mp m with l|l|l
    · exact c.ne l
    · exact b.ne l.symm
    exact ne l.symm
  have zU := (r.all (N.jordan a b c)).symm.subset (Or.inr (Or.inl (N.ends b).2))
  have zH := closure_mono sub zU.1
  exact absent (g.subset ⟨zH,fun m => miss' (interior_subset m)⟩)

theorem three [Finite V] (full : N.Full) (r : Region N.ink W)
    (a : N.g.Adj x y) (line : N.line s(x,y) ⊆ frontier W)
    (b : N.g.Adj y z) (c : N.g.Adj z x) (mz : N.p z ∈ frontier W)
    (mw : N.p w ∈ frontier W) : w = x ∨ w = y ∨ w = z := by
  by_contra! notin
  obtain ⟨wx,wy,wz⟩ := notin
  have d := full r (line (N.ends a).2) mw wy.symm
  have f := full r mw (line (N.ends a).1) wx
  have sub := N.tri_sub a b c
  have sub' := N.tri_sub a d f
  obtain ⟨U,u,eq,off⟩ := opposite (N.jordan a b c) r.con (r.off.trans (compl_subset_compl.mpr sub))
  obtain ⟨H,h,eq',away⟩ := opposite (N.jordan a d f) r.con (r.off.trans (compl_subset_compl.mpr sub'))
  have dis := N.apart a b c d f wz u h eq' (disjoint_left.mp (off.closure_left u.op) mw.1)
    (disjoint_left.mp (away.closure_left h.op) mz.1)
  obtain ⟨t,m⟩ := (N.arc a).inner
  exact (N.arc a).no_three (N.sub a) (N.closed_off a) m
    ⟨r.op,r.surround,r.off.trans (compl_subset_compl.mpr (N.sub a)),(line m.1).1⟩
    ⟨u.op,u.surround.trans sub,fun _ k l => u.off k (.inl l),(eq.symm.subset (.inl m.1)).1⟩
    ⟨h.op,h.surround.trans sub',fun _ k l => h.off k (.inl l),(eq'.symm.subset (.inl m.1)).1⟩
    off away dis

#print axioms three

end Net
end Diao.Plot
end
