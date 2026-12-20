module

public import Diao.Slit

/-! Join differently labelled vertices across a common complementary
region. A return path on one bank closes up to a wall with no other
points of the drawing on it. -/

@[expose] public section

open Set Function Topology TauCeti

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)

variable {x y z : Sphere} {L S U : Set Sphere}

lemma bridge (c : IsClosed S) (u : Region S U) (a : Entry U x) (b : Entry U y)
    (p : x ∈ S) (q : y ∈ S) (ne : x ≠ y) :
    ∃ A : Seam, A.J ∩ S = {x,y} := by
  obtain ⟨L,h,sub⟩ := Entry.join u.op u.con.2 a b (fun t => u.off t p) (fun t => u.off t q) ne
  have clean : L ∩ S = {x,y} := by
    refine subset_antisymm ?_ (pair_subset_iff.mpr ⟨⟨h.ends_mem.1,p⟩,h.ends_mem.2,q⟩)
    exact fun _ m => (sub m.1).imp_right (fun k => k.resolve_right (fun t => u.off t m.2))
  have off : (S ∪ L) \ (L \ {x,y}) = S := by
    ext w; have e : w ∈ L ∧ w ∈ S ↔ w = x ∨ w = y := Set.ext_iff.mp clean w
    simp only [mem_sdiff,mem_union,mem_insert_iff,mem_singleton_iff]; tauto
  have cl := c.union h.closed
  obtain ⟨B,_,l,_⟩ := h.banks (S := S ∪ L) subset_union_right (by rwa [off])
  obtain ⟨V,v,inV⟩ := around cl l.con l.off
  obtain ⟨w,m⟩ := h.inner
  have r := h.rev.touches subset_union_right (by rw [pair_comm,off]; exact c) v
    (show w ∈ L \ {y,x} by rwa [pair_comm]) (closure_mono inV (l.limit m.1))
  obtain ⟨T,j,s⟩ := Entry.join v.op v.con.2 (l.land.mono inV) r.1 (fun t => v.off t (.inl p))
    (fun t => v.off t (.inl q)) ne
  have meet : L ∩ T = {x,y} := subset_antisymm
    (fun _ e => (s e.2).imp_right (fun k => k.resolve_right (fun m => v.off m (.inr e.1))))
    (pair_subset_iff.mpr ⟨⟨h.ends_mem.1,j.ends_mem.1⟩,h.ends_mem.2,j.ends_mem.2⟩)
  have wall : IsJordanCurve (L ∪ T) := by
    obtain ⟨_,_,i,_,_,rfl⟩ := h
    obtain ⟨_,_,j,_,_,rfl⟩ := j
    exact isJordanCurve_range_union_range_of_inter_eq_pair i j meet
  obtain ⟨_,out⟩ := outside wall
  obtain ⟨P,Q,banks,_⟩ := shores wall out
  refine ⟨⟨_,fun e => if e then Q else P,wall,banks⟩,?_⟩
  change (L ∪ T) ∩ S = _
  rw [union_inter_distrib_right,clean]
  exact union_eq_self_of_subset_right (fun _ m =>
    (s m.1).imp_right (fun k => k.resolve_right (fun t => v.off t (.inl m.2))))

namespace Net
variable {V : Type} [Finite V] (N : Net V) {i j : V} {T : Type}

omit [Finite V] in
theorem Keeps.ink {M : Net V} (k : N.Keeps M) : N.ink ⊆ M.ink := by
  rintro _ (⟨x,rfl⟩|h)
  · exact .inl ⟨x,congrFun k.pins _⟩
  obtain ⟨e,a,f⟩ := N.mem_union.mp h
  exact M.subset (SimpleGraph.edgeSet_mono k.sub a) ((k.same _ a).symm.subset f)

theorem cofacial [Fintype V] (n : 3 ≤ Fintype.card V) (f : V → T) (d : f i ≠ f j) :
    ∃ U, Region N.ink U ∧ ∃ a b, N.p a ∈ frontier U ∧ N.p b ∈ frontier U ∧ f a ≠ f b := by
  let _ : Nonempty V := ⟨i⟩
  obtain ⟨M,k,tr,_,_,_⟩ := N.extend n
  by_contra bad
  have same {a b} (e : M.g.Adj a b) : f a = f b := by
    obtain ⟨r,_,_,atEdge⟩ := M.two tr e
    obtain ⟨U,u,inU⟩ := around N.closed r.property.con
      (r.property.off.trans (compl_subset_compl.mpr (k.ink N)))
    have inc (x) (h : M.corner x r) : N.p x ∈ frontier U :=
      u.bd (N.vertex x) ((congrFun k.pins x) ▸ closure_mono inU h)
    obtain ⟨m,h⟩ := (atEdge _).mpr (Or.inl rfl)
    exact by_contra fun ne => bad ⟨_,u,a,b,inc _ m,inc _ h,ne⟩
  apply d
  have h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
    ((M.connected_graph tr).preconnected i j)
  clear d
  induction h with
  | refl => rfl
  | tail _ a ih => exact ih.trans (same a)

theorem pair {x y} (px : x ∈ range N.p) (py : y ∈ range N.p) (ne : x ≠ y)
    (u : Region N.ink U) (a : x ∈ frontier U) (b : y ∈ frontier U) :
    ∃ A : Seam, A.J ∩ N.ink = {x,y} := by
  obtain ⟨i,rfl⟩ := px; obtain ⟨j,rfl⟩ := py
  exact bridge N.closed u (N.entry u a) (N.entry u b) (N.vertex _) (N.vertex _) ne

end Net

namespace Strings
variable {I : Type} (S : Strings I)

theorem neighbours {W : Set Sphere} (sub : W ⊆ S.X) (many : 1 < W.ncard)
    (none : ∀ i, S.a i ∉ W ∨ S.b i ∉ W)
    (tag : ∀ z ∈ S.X, z ∉ W → ∃ w ∈ W,
      ∀ U, Region S.net.ink U → z ∈ frontier U → w ∈ frontier U) :
    ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ∃ A : Seam, A.J ∩ S.net.ink = {x,y} := by
  classical
  let _ := S.fin.fintype
  obtain ⟨x,px,y,py,ne⟩ := not_subsingleton_iff.mp
    (show ¬ W.Subsingleton from fun e => many.not_ge
      ((ncard_le_one_iff (S.fin.subset sub)).mpr fun a b => e a b))
  have pins : range S.net.p = S.X := Subtype.range_val
  by_cases n : 3 ≤ Fintype.card S.X
  · have label (z : S.X) : ∃ w ∈ W, (z.val ∈ W → w = z.val) ∧
        ∀ U, Region S.net.ink U → z.val ∈ frontier U → w ∈ frontier U := by
      by_cases h : z.val ∈ W
      · exact ⟨_,h,fun _ => rfl,fun _ _ => id⟩
      obtain ⟨w,m,k⟩ := tag _ z.property h
      exact ⟨w,m,fun t => (h t).elim,k⟩
    choose f loc fixed hit using label
    have diff : f ⟨x,sub px⟩ ≠ f ⟨y,sub py⟩ := by rw [fixed _ px,fixed _ py]; exact ne
    obtain ⟨U,u,a,b,ha,hb,d⟩ := S.net.cofacial n f diff
    exact ⟨_,loc a,_,loc b,d,S.net.pair (pins.symm.subset (sub (loc a)))
      (pins.symm.subset (sub (loc b))) d u (hit a U u ha) (hit b U u hb)⟩
  have eq : S.X = W := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at n
    exact (eq_of_subset_of_ncard_le sub (by omega) S.fin).symm
  have empty (i : I) : False := (none i).elim (fun e => e (eq.subset (S.start i)))
    (fun e => e (eq.subset (S.stop i)))
  have ink : S.net.ink = S.X := by
    refine subset_antisymm ?_ (fun _ m => S.pinned m)
    rintro z (m|m)
    · exact pins.subset m
    obtain ⟨e,h,_⟩ := S.net.mem_union.mp m
    exact (empty (S.line h).choose).elim
  have con : IsConnected S.net.inkᶜ := by rw [ink]; exact finite_off S.fin ⟨_,sub px⟩
  obtain ⟨_,u,h⟩ := around S.net.closed con Subset.rfl
  have all := (S.net.dense.mono h).closure_eq
  have k (z) (m : z ∈ W) := u.bd (S.pinned (sub m)) (all.symm.subset (mem_univ z))
  exact ⟨_,px,_,py,ne,S.net.pair (pins.symm.subset (sub px)) (pins.symm.subset (sub py)) ne
    u (k x px) (k y py)⟩

#print axioms neighbours

end Strings
end Diao.Plot
end
