module

public import Diao.Bank

/-!
Complementary regions. Two different arguments use the same local
fact: at most two disjoint open sets bounded by a drawing can approach
an interior point of a given edge.
-/

@[expose] public section

open Set Function Topology Metric TauCeti

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)

structure Region (S U : Set Sphere) : Prop where
  op : IsOpen U
  con : IsConnected U
  off : U ⊆ Sᶜ
  surround : frontier U ⊆ S

variable {S U V W T L : Set Sphere} {x y z : Sphere}

theorem capture (op : IsOpen U) (con : IsPreconnected V) (av : V ⊆ (frontier U)ᶜ)
    (m : (V ∩ U).Nonempty) : V ⊆ U := by
  have sub : V ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    apply or_iff_not_imp_left.mpr
    exact fun ne h => av hz ((op.frontier_eq).symm.subset ⟨h,ne⟩)
  obtain ⟨a,u,v⟩ := m
  exact (con.subset_or_subset op isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.mpr subset_closure) sub).resolve_right
      (fun h => h u (subset_closure v))

theorem Region.absorb (h : Region S U) (c : IsPreconnected V) (off : V ⊆ Sᶜ)
    (m : (V ∩ U).Nonempty) : V ⊆ U :=
  capture h.op c (off.trans (compl_subset_compl.mpr h.surround)) m

theorem Region.eq (h : Region S U) (k : Region S V) (m : (U ∩ V).Nonempty) : U = V :=
  subset_antisymm (k.absorb h.con.2 h.off m) (h.absorb k.con.2 k.off (inter_comm U V ▸ m))

theorem Region.dis (h : Region S U) (k : Region S V) (ne : U ≠ V) : Disjoint U V :=
  disjoint_left.mpr fun _ a b => ne (h.eq k ⟨_,a,b⟩)

theorem Region.bd (h : Region S U) (hs : x ∈ S) (hc : x ∈ closure U) : x ∈ frontier U :=
  ⟨hc,fun p => h.off (interior_subset p) hs⟩

theorem through (cl : IsClosed S) (hx : x ∉ S) : ∃ U, Region S U ∧ x ∈ U := by
  let _ : LocallyPathConnectedSpace Sphere := ChartedSpace.locallyPathConnectedSpace Surgery.Plane _
  have p : x ∈ connectedComponentIn Sᶜ x := mem_connectedComponentIn hx
  have op := cl.isOpen_compl.connectedComponentIn (x := x)
  refine ⟨_,⟨op,⟨⟨_,p⟩,isPreconnected_connectedComponentIn⟩,connectedComponentIn_subset _ _,?_⟩,p⟩
  intro y hy
  by_contra miss
  have q : y ∈ connectedComponentIn Sᶜ y := mem_connectedComponentIn miss
  obtain ⟨z,z₁,z₂⟩ := mem_closure_iff_nhds.mp hy.1 _ (cl.isOpen_compl.connectedComponentIn.mem_nhds q)
  rw [op.frontier_eq,connectedComponentIn_eq z₂,← connectedComponentIn_eq z₁] at hy
  exact hy.2 q

theorem around (cl : IsClosed S) (c : IsConnected V) (off : V ⊆ Sᶜ) :
    ∃ U, Region S U ∧ V ⊆ U := by
  obtain ⟨p,hp⟩ := c.1
  obtain ⟨U,h,m⟩ := through cl (off hp)
  exact ⟨_,h,h.absorb c.2 off ⟨_,hp,m⟩⟩

theorem Region.single (h : Region S U) (m : x ∈ frontier U)
    (small : insert x (frontier U)ᶜ ∈ 𝓝 x) : Entry U x := by
  obtain ⟨V,v,sub,con⟩ := puncture small
  apply isolated
  have ne : x ∉ U := fun p => m.2 (h.op.interior_eq.symm.subset p)
  obtain ⟨q,qv,qu⟩ := mem_closure_iff_nhds.mp m.1 V v
  have near : V \ {x} ⊆ U := capture h.op con.2 (fun _ a => (sub a.1).resolve_left a.2)
    ⟨q,⟨qv,fun e => ne (e ▸ qu)⟩,qu⟩
  exact Filter.mem_of_superset v fun _ a => or_iff_not_imp_left.mpr fun e => near ⟨a,e⟩

theorem by_bank {A B : Set Sphere} (a : Bank S L x A) (b : Bank S L x B)
    (near : L ∪ (A ∪ B) ∈ 𝓝 z) (op : IsOpen U) (hs : frontier U ⊆ S)
    (off : U ⊆ Lᶜ) (hz : z ∈ closure U) : A ⊆ U ∨ B ⊆ U := by
  obtain ⟨w,m,u⟩ := mem_closure_iff_nhds.mp hz _ near
  rcases m.resolve_left (off u) with k|k
  · exact .inl (capture op a.con.2 (a.off.trans (compl_subset_compl.mpr hs)) ⟨_,k,u⟩)
  exact .inr (capture op b.con.2 (b.off.trans (compl_subset_compl.mpr hs)) ⟨_,k,u⟩)

theorem Bank.touches (b : Bank S L x V) (s : L ⊆ S) (h : Region S U) (inU : V ⊆ U) :
    Entry U x ∧ L ⊆ frontier U :=
  ⟨b.land.mono inU,fun _ m => h.bd (s m) (closure_mono inU (b.limit m))⟩

theorem Edge.touches (e : Edge x y L) (s : L ⊆ S) (cl : IsClosed (S \ (L \ {x,y})))
    (h : Region S U) (m : z ∈ L \ {x,y}) (hz : z ∈ closure U) :
    Entry U x ∧ L ⊆ frontier U := by
  obtain ⟨A,B,a,b,near⟩ := e.banks s cl
  exact (by_bank a b (near _ m) h.op h.surround (h.off.trans (compl_subset_compl.mpr s)) hz).elim
    (a.touches s h) (b.touches s h)

structure Beside (S L : Set Sphere) (z : Sphere) (U : Set Sphere) : Prop where
  op : IsOpen U
  bd : frontier U ⊆ S
  off : U ⊆ Lᶜ
  near : z ∈ closure U

theorem Edge.no_three (e : Edge x y L) (s : L ⊆ S) (cl : IsClosed (S \ (L \ {x,y})))
    (m : z ∈ L \ {x,y}) (u : Beside S L z U) (v : Beside S L z V) (w : Beside S L z W)
    (uv : Disjoint U V) (uw : Disjoint U W) (vw : Disjoint V W) : False := by
  obtain ⟨A,B,a,b,near⟩ := e.banks s cl
  have split {T} (h : Beside S L z T) := by_bank a b (near _ m) h.op h.bd h.off h.near
  have bad {C D E : Set Sphere} (n : C.Nonempty) (d : Disjoint D E) (l : C ⊆ D) (r : C ⊆ E) :=
    disjoint_left.mp d (l n.choose_spec) (r n.choose_spec)
  rcases split u with i|i <;> rcases split v with j|j <;> rcases split w with k|k <;>
    first | exact bad a.con.1 uv i j | exact bad b.con.1 uv i j |
      exact bad a.con.1 uw i k | exact bad b.con.1 uw i k |
      exact bad a.con.1 vw j k | exact bad b.con.1 vw j k

#print axioms through
#print axioms Edge.touches
#print axioms Edge.no_three

end Diao.Plot
end
