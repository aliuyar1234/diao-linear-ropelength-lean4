module

public import Diao.Fourth

/-! There are three corners, and every side of the triangle lies on the boundary. -/

@[expose] public section

open Set Function Topology
open scoped Classical

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)

theorem dense_off {S : Set Sphere} (h : S.Finite) : Dense Sᶜ := by
  intro x
  have op := (h.sdiff (t := {x})).isClosed.isOpen_compl
  have sub : (S \ {x})ᶜ ∩ {x}ᶜ ⊆ Sᶜ := fun _ k m => k.1 ⟨m,k.2⟩
  exact closure_mono sub (op.inter_closure ⟨fun k => k.2 rfl,dense_except x x⟩)

theorem Region.blocks {S U L : Set Sphere} (r : Region S U) (c : IsPreconnected Lᶜ)
    (l : L ⊆ S) (m : frontier U ⊆ L) : S ⊆ L := by
  obtain ⟨z,hz⟩ := r.con.1
  have sub := capture r.op c (compl_subset_compl.mpr m) ⟨_,fun k => r.off hz (l k),hz⟩
  exact fun _ h => by_contra fun n => r.off (sub n) h

namespace Net

variable {V : Type} (N : Net V) {x y z i j : V} {U : Set Sphere}

lemma ends_tri (e : N.g.Adj i j) (hi : i = x ∨ i = y ∨ i = z) (hj : j = x ∨ j = y ∨ j = z) :
    N.line s(i,j) ⊆ N.tri x y z := by
  have ne := e.ne
  have h : s(i,j) = s(x,y) ∨ s(i,j) = s(y,z) ∨ s(i,j) = s(z,x) := by
    simp only [Sym2.eq_iff]; grind
  rcases h with h|h|h <;> rw [h]
  · exact subset_union_left
  · exact subset_union_left.trans subset_union_right
  exact subset_union_right.trans subset_union_right

def Triangulated : Prop := ∀ {U}, Region N.ink U →
  ∃ x y z, N.g.Adj x y ∧ N.g.Adj y z ∧ N.g.Adj z x ∧ frontier U = N.tri x y z

variable [Fintype V] (n : 3 ≤ Fintype.card V)
include n

private lemma first (full : N.Full) (u : Region N.ink U) :
    ∃ x y, N.g.Adj x y ∧ N.line s(x,y) ⊆ frontier U := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨y,diff⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
  by_contra no
  have sm : frontier U ⊆ range N.p := by
    intro z h
    rcases N.where_ink (u.surround h) with m|⟨_,_,a,m⟩
    · exact m
    exact (no ⟨_,_,a,(N.touch u a m h.1).2⟩).elim
  have fin := finite_range N.p
  have all := u.blocks (finite_off fin ⟨_,mem_range_self x⟩).2 subset_union_left sm
  have eq : U = (range N.p)ᶜ := by
    refine subset_antisymm (fun _ m k => u.off m (.inl k)) ?_
    obtain ⟨_,p⟩ := u.con.1
    exact u.absorb (finite_off fin ⟨_,mem_range_self x⟩).2 (compl_subset_compl.mpr all)
      ⟨_,fun k => u.off p (.inl k),p⟩
  have v (i) := u.bd (N.vertex i) (by rw [eq]; exact dense_off fin _)
  have a := full u (v y) (v x) diff
  obtain ⟨t,m⟩ := (N.arc a).inner
  exact N.clean a m (all (N.sub a m.1))

private lemma third (u : Region N.ink U) (a : N.g.Adj x y) :
    ∃ z, N.p z ∈ frontier U ∧ z ≠ x ∧ z ≠ y := by
  have small : ({x,y} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair a.ne,Finset.card_univ]; omega
  obtain ⟨z,_,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp only [Finset.mem_insert,Finset.mem_singleton] at ne
  have out : N.p z ∉ N.line s(x,y) := fun m => ne (N.pins a m)
  have con : IsConnected (N.line s(x,y))ᶜ := by
    obtain ⟨p,_,i,_,_,r⟩ := N.arc a
    rw [← r] at out ⊢
    exact arc_off i out
  by_contra! few
  have pair {w} (m : N.p w ∈ frontier U) : w = x ∨ w = y := or_iff_not_imp_left.mpr (few w m)
  apply out
  refine u.blocks con.2 (N.sub a) ?_ (N.vertex z)
  intro t m
  rcases N.where_ink (u.surround m) with ⟨i,rfl⟩|⟨i,j,e,h⟩
  · rcases pair m with rfl|rfl
    · exact (N.ends a).1
    exact (N.ends a).2
  have k := (N.touch u e h m.1).2
  have l := pair (k (N.ends e).1)
  have r := pair (k (N.ends e).2)
  have eq : s(i,j) = s(x,y) := by rw [Sym2.eq_iff]; have := e.ne; grind
  rw [← eq]; exact h.1

theorem triangular (full : N.Full) : N.Triangulated := by
  intro U r
  obtain ⟨x,y,a,m⟩ := N.first n full r
  obtain ⟨z,k,dx,dy⟩ := N.third n r a
  have b := full r (m (N.ends a).2) k dy.symm
  have c := full r k (m (N.ends a).1) dx
  have pins {w} (h : N.p w ∈ frontier U) := N.three full r a m b c k h
  refine ⟨x,y,z,a,b,c,Region.all (N.jordan a b c)
    ⟨r.op,r.con,r.off.trans (compl_subset_compl.mpr (N.tri_sub a b c)),?_⟩⟩
  intro t h
  rcases N.where_ink (r.surround h) with ⟨w,rfl⟩|⟨i,j,e,l⟩
  · exact (N.tri_pin a b c).mpr (pins h)
  have p := (N.touch r e l h.1).2
  exact N.ends_tri e (pins (p (N.ends e).1)) (pins (p (N.ends e).2)) l.1

#print axioms triangular

end Net
end Diao.Plot
end
