module

public import Diao.Lens
import Mathlib.Topology.Subpath
import TauCeti.Topology.UnitInterval.Basic

/-!
A landing at a vertex consists of one approach through the open face
and a second approach disjoint from the first. The second approach lets
us complete a new edge to a Jordan curve even for a disconnected graph.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Plot

open Surgery (Sphere)

variable {U W A S : Set Sphere} {x y : Sphere}

theorem Access.mono (e : Access A x) (sub : A ⊆ U) : Access U x := by
  obtain ⟨p,hp,r⟩ := e
  exact ⟨p,sub hp,r.mono (insert_subset_insert sub)⟩

theorem Access.near (e : Access A x) (h : W ∈ 𝓝 x) : Access (A ∩ W) x := by
  obtain ⟨p,hp,rfl|⟨a,i,sub⟩⟩ := e
  · exact ⟨x,⟨hp,mem_of_mem_nhds h⟩,.inl rfl⟩
  have nh : a ⁻¹' W ∈ 𝓝 0 := a.continuous.continuousAt (by rwa [a.source] : W ∈ 𝓝 (a 0))
  obtain ⟨t,pos,ht⟩ := exists_Ico_subset_of_mem_nhds nh ⟨1,zero_lt_one⟩
  obtain ⟨s,hs,st⟩ := exists_between pos
  let b := (a.subpath 0 s).cast a.source.symm rfl
  have ne : a s ≠ x := fun eq => hs.ne' (i (eq.trans a.source.symm))
  refine ⟨a s,⟨(sub (mem_range_self s)).resolve_left ne,ht ⟨hs.le,st⟩⟩,.inr ⟨b,?_,?_⟩⟩
  · exact i.comp (Icc.convexComb_injective hs.ne)
  rw [show ⇑b = a.subpath 0 s from Path.cast_coe ..,a.range_subpath_of_le _ _ hs.le]
  rintro _ ⟨r,hr,rfl⟩
  exact (sub (mem_range_self r)).imp_right fun m => ⟨m,ht ⟨hr.1,hr.2.trans_lt st⟩⟩

theorem Access.leg (e : Access A x) (off : x ∉ A) :
    ∃ (p : Sphere) (a : Path x p), p ∈ A ∧ Injective a ∧ range a ⊆ insert x A := by
  obtain ⟨p,hp,q|⟨a,i,sub⟩⟩ := e
  · exact (off (q.symm ▸ hp)).elim
  exact ⟨p,a,hp,i,sub⟩

def Entry (U : Set Sphere) (x : Sphere) :=
  ∃ W ⊆ U, Access W x ∧ Access (insert x W)ᶜ x

theorem Entry.localize (h : Entry U x) (m : W ∈ 𝓝 x) : Entry (U ∩ W) x := by
  obtain ⟨A,sub,p,q⟩ := h
  exact ⟨A ∩ W,inter_subset_inter_left _ sub,p.near m,
    q.mono (compl_subset_compl.mpr (insert_subset_insert inter_subset_left))⟩

theorem Entry.mono (h : Entry U x) (sub : U ⊆ W) : Entry W x := by
  obtain ⟨A,k,t⟩ := h
  exact ⟨A,k.trans sub,t⟩

theorem isolated (m : insert x U ∈ 𝓝 x) : Entry U x := by
  obtain ⟨z,ne⟩ := other x
  obtain ⟨f,emb,ran⟩ := Paint.sky z
  obtain ⟨p,rfl⟩ := ran.symm.subset (show x ∈ {z}ᶜ from ne.symm)
  let a : unitInterval → Sphere := fun t => f (p+t.val)
  let b : unitInterval → Sphere := fun t => f (p-t.val)
  have ca : Continuous a := emb.continuous.comp (by fun_prop)
  have cb : Continuous b := emb.continuous.comp (by fun_prop)
  have ia : Injective a := fun _ _ e => Subtype.ext (Complex.ofReal_injective
    (add_left_cancel (emb.injective e)))
  have ib : Injective b := fun _ _ e => Subtype.ext (Complex.ofReal_injective
    (sub_right_inj.mp (emb.injective e)))
  let u : Path (f p) (a 1) := ⟨⟨_,ca⟩,by simp [a],rfl⟩
  let v : Path (f p) (b 1) := ⟨⟨_,cb⟩,by simp [b],rfl⟩
  have e : Access (range u \ {f p}) (f p) := by
    refine ⟨a 1,⟨u.target_mem_range,fun he => one_ne_zero (ia (Eq.trans he u.source.symm))⟩,
      .inr ⟨u,ia,?_⟩⟩
    exact fun q h => or_iff_not_imp_left.mpr fun n => ⟨h,n⟩
  have fwd (s t) (h : b s = a t) : s = 0 := by
    have eq : p - s.val = p + (t.val:ℂ) := emb.injective h
    have val := congrArg Complex.re eq
    simp at val
    exact Subtype.ext (show s.val = 0 by linarith [s.property.1,t.property.1])
  have r : Access (range u)ᶜ (f p) := by
    refine ⟨b 1,fun ⟨t,h⟩ => one_ne_zero (fwd 1 t h.symm),.inr ⟨v,ib,?_⟩⟩
    rintro _ ⟨s,rfl⟩
    exact or_iff_not_imp_right.mpr fun h => by
      obtain ⟨t,ht⟩ := notMem_compl_iff.mp h
      rw [fwd s t ht.symm]; exact v.source
  refine ⟨_,?_,e.near m,r.mono (compl_subset_compl.mpr ?_)⟩
  · exact fun _ h => h.2.resolve_left h.1.2
  exact insert_subset u.source_mem_range (inter_subset_left.trans sdiff_subset)

private theorem spare {p : Sphere} {a : Path x p} (r : range a ⊆ insert x A)
    (e : Access (insert x A)ᶜ x) (cl : IsClosed S) (out : x ∉ S)
    (sub : W ⊆ range a ∪ S) : Access Wᶜ x := by
  apply (e.near (cl.isOpen_compl.mem_nhds out)).mono
  exact fun _ m h => (sub h).elim (fun n => m.1 (r n)) m.2

theorem Entry.join (op : IsOpen U) (con : IsPreconnected U) (hx : Entry U x) (hy : Entry U y)
    (ox : x ∉ U) (oy : y ∉ U) (ne : x ≠ y) : ∃ L, Edge x y L ∧ L ⊆ insert x (insert y U) := by
  obtain ⟨A,r,hx,s⟩ := hx
  obtain ⟨B,t,hy,w⟩ := hy
  obtain ⟨p,a,hp,ia,ra⟩ := hx.leg (fun m => ox (r m))
  obtain ⟨q,b,hq,ib,rb⟩ := hy.leg (fun m => oy (t m))
  obtain ⟨T,k,tu,path⟩ : ∃ T, IsCompact T ∧ T ⊆ U ∧ Reach T p q := by
    rcases open_reach op con (r hp) (t hq) with h|⟨c,i,l⟩
    · exact ⟨∅,isCompact_empty,empty_subset _,.inl h⟩
    exact ⟨_,isCompact_range c.continuous,l,.inr ⟨c,i,Subset.rfl⟩⟩
  let V := range a ∪ (range b ∪ T)
  have xa : Reach V x p := .inr ⟨a,ia,subset_union_left⟩
  have yb : Reach V y q := .inr ⟨b,ib,subset_union_left.trans subset_union_right⟩
  obtain ⟨c,i,l⟩ := ((xa.trans (path.mono (subset_union_right.trans subset_union_right))).trans
    yb.symm).resolve_left ne
  have ac := isCompact_range a.continuous
  have bc := isCompact_range b.continuous
  have u : Access (range c)ᶜ x := spare ra s (bc.union k).isClosed
    (fun h => ox (h.elim (fun m => t ((rb m).resolve_left ne)) (fun m => tu m))) l
  have v : Access (range c)ᶜ y := spare rb w (ac.union k).isClosed
    (fun h => oy (h.elim (fun m => r ((ra m).resolve_left ne.symm)) (fun m => tu m)))
    (by rw [union_left_comm]; exact l)
  obtain ⟨d,j,f⟩ := connect (isCompact_range c.continuous).isClosed.isOpen_compl
    (arc_off i u.choose_spec.1).2 u v ne
  refine ⟨_,⟨c,d,i,j,?_,rfl⟩,l.trans ?_⟩
  · refine subset_antisymm ?_ (pair_subset_iff.mpr ⟨⟨c.source_mem_range,d.source_mem_range⟩,
      ⟨c.target_mem_range,d.target_mem_range⟩⟩)
    exact fun _ h => (f h.2).imp_right (fun m => m.resolve_right (fun n => n h.1))
  exact union_subset (ra.trans (insert_subset_insert (r.trans (subset_insert ..))))
    ((union_subset (rb.trans (insert_subset_insert t)) (tu.trans (subset_insert ..))).trans
      (subset_insert ..))

#print axioms Access.near
#print axioms isolated
#print axioms Entry.join

end Diao.Plot
end
