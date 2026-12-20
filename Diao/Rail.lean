module

public import Diao.Augment

/-! A graph-theoretic simple cycle gives a Jordan curve, with exactly the specified support. -/

@[expose] public section

open Set Function TauCeti SimpleGraph.Walk

noncomputable section
namespace Diao.Plot.Net
open Surgery (Sphere)

variable {V : Type} (N : Net V) {x y z w : V} {t : Sphere}

def rail (p : N.g.Walk x y) := N.union {e | e ∈ p.edges}

lemma on_rail (p : N.g.Walk x y) : t ∈ N.rail p ↔ ∃ e ∈ p.edges, t ∈ N.line e := N.mem_union

lemma rail_sub (p : N.g.Walk x y) : N.rail p ⊆ N.ink := by
  intro t h
  obtain ⟨e,m,k⟩ := (N.on_rail _).mp h
  exact N.subset (p.edges_subset_edgeSet m) k

lemma rail_vertex (p : N.g.Walk x y) (m : N.p z ∈ N.rail p) : z ∈ p.support := by
  obtain ⟨e,h,k⟩ := (N.on_rail _).mp m
  induction e using Sym2.inductionOn with
  | mk a b => exact mem_support_of_mem_edges h (Sym2.mem_iff.mpr (N.pins (p.adj_of_mem_edges h) k))

lemma rail_inner (p : N.g.Walk x y) (a : N.g.Adj z w) (m : t ∈ N.interiorEdge z w) :
    t ∈ N.rail p ↔ s(z,w) ∈ p.edges := by
  refine ⟨fun k => ?_,fun k => (N.on_rail _).mpr ⟨_,k,m.1⟩⟩
  obtain ⟨e,h,k⟩ := (N.on_rail _).mp k
  rwa [N.unique a (p.edges_subset_edgeSet h) (N.clean a m) m.1 k]

lemma rail_cons (a : N.g.Adj x y) (p : N.g.Walk y z) :
    N.rail (.cons a p) = N.line s(x,y) ∪ N.rail p := by
  ext t
  simp only [on_rail,edges_cons,List.mem_cons,Set.mem_union]
  constructor
  · rintro ⟨_,rfl|m,h⟩
    · exact .inl h
    exact .inr ⟨_,m,h⟩
  rintro (h|⟨_,m,h⟩)
  · exact ⟨_,.inl rfl,h⟩
  exact ⟨_,.inr m,h⟩

@[simp] lemma rail_nil (x : V) : N.rail (.nil : N.g.Walk x x) = ∅ := by ext; simp [on_rail]

theorem simple_path (p : N.g.Walk x y) (i : p.IsPath) (ne : x ≠ y) :
    ∃ a : Path (N.p x) (N.p y), Injective a ∧ range a = N.rail p := by
  induction p with
  | nil => exact (ne rfl).elim
  | @cons x z y a p ih =>
    obtain ⟨u,_,iu,_,_,e⟩ := N.arc a
    rw [N.rail_cons]
    rcases eq_or_ne z y with rfl|diff
    · rw [(isPath_iff_nil.mp i.of_cons).eq_nil,N.rail_nil,union_empty]
      exact ⟨_,iu,e⟩
    obtain ⟨v,iv,f⟩ := ih i.of_cons diff
    have fresh := (List.nodup_cons.mp i.isTrail.edges_nodup).1
    have miss := (List.nodup_cons.mp i.support_nodup).1
    have meet : range u ∩ range v = {N.p z} := by
      refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨u.target_mem_range,v.source_mem_range⟩)
      rw [e,f]
      rintro t ⟨m,k⟩
      by_contra out
      exact fresh ((N.rail_inner p a ⟨m,fun h => miss (N.rail_vertex p
        ((h.resolve_right out) ▸ k))⟩).mp k)
    exact ⟨_,Path.injective_trans iu iv meet,by rw [Path.trans_range,e,f]⟩

theorem loop (p : N.g.Walk x x) (c : p.IsCycle) : IsJordanCurve (N.rail p) := by
  cases p with
  | nil => exact (c.ne_nil rfl).elim
  | cons a p =>
    obtain ⟨i,fresh⟩ := (cons_isCycle_iff _ _).mp c
    obtain ⟨u,_,iu,_,_,e⟩ := N.arc a
    obtain ⟨v,iv,f⟩ := N.simple_path p i a.ne.symm
    rw [N.rail_cons,← e,← f,← v.symm_range]
    apply isJordanCurve_range_union_range_of_inter_eq_pair iu (Path.injective_symm_iff.mpr iv)
    refine subset_antisymm ?_ (pair_subset_iff.mpr ⟨⟨u.source_mem_range,v.symm.source_mem_range⟩,
      ⟨u.target_mem_range,v.symm.target_mem_range⟩⟩)
    rw [e,v.symm_range,f]
    exact fun _ h => by_contra fun out => fresh ((N.rail_inner p a ⟨h.1,out⟩).mp h.2)

def tri (x y z : V) := N.line s(x,y) ∪ (N.line s(y,z) ∪ N.line s(z,x))

theorem jordan (a : N.g.Adj x y) (b : N.g.Adj y z) (c : N.g.Adj z x) :
    IsJordanCurve (N.tri x y z) := by
  let p := cons a (.cons b (.cons c .nil))
  have cycle : p.IsCycle := by
    simp [p,cons_isCycle_iff,cons_isPath_iff,a.ne,a.ne.symm,b.ne,c.ne,c.ne.symm]
  simpa only [p,rail_cons,rail_nil,union_empty,tri] using N.loop p cycle

#print axioms loop
#print axioms jordan

end Diao.Plot.Net
end
