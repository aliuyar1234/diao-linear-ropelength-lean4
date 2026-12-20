module

public import Diao.Triangle

/-!
A bond really is a single simple cycle. Removing one of its edges cannot
disconnect the endpoints: a face boundary meets every cut evenly. Close a
simple return path by the removed edge, fill it, and use minimality.
-/

@[expose] public section

open Function Set SimpleGraph
open scoped Classical

noncomputable section
namespace Diao.Mesh

variable {V F : Type} {M : Mesh V F} {x y : V}

def steps : ∀ {a b}, M.graph.Walk a b → Chain V
  | _,_,.nil => 0
  | a,_,.cons (v := b) _ q => steps q + edge a b

lemma steps_count (p : M.graph.Walk x y) (a b : V) :
    steps p (spike a b) = (p.edges.count s(a,b) : Bit) := by
  induction p with
  | nil => simp [steps]
  | cons h p ih =>
    rw [steps,LinearMap.add_apply,ih,spike_iff h.ne,Walk.edges_cons,List.count_cons]
    simp

lemma steps_test {p : M.graph.Walk x x} (h : p.IsCycle) (a b : V) :
    steps p (spike a b) ≠ 0 ↔ s(a,b) ∈ p.edges := by
  rw [steps_count]
  by_cases hit : s(a,b) ∈ p.edges
  · simp [List.count_eq_one_of_mem h.isTrail.edges_nodup hit,hit]
  simp [List.count_eq_zero_of_not_mem hit,hit]

lemma steps_diff (g : V → Bit) (w : Form V)
    (hg : ∀ a b, M.graph.Adj a b → edge a b w = g a + g b) (p : M.graph.Walk x y) :
    steps p w = g x + g y := by
  induction p with
  | nil => simp [steps,ZModModule.add_self]
  | cons h p ih =>
    rw [steps,LinearMap.add_apply,ih,hg _ _ h,add_comm (g _ + g _),ZModModule.add_add_add_cancel]

lemma curl_diff (g : V → Bit) (w : Form V)
    (hg : ∀ a b, M.graph.Adj a b → edge a b w = g a + g b) : M.curl w = 0 := by
  funext f
  rw [curl_val,hg _ _ (M.ab f),hg _ _ (M.bc f),hg _ _ (M.ca f),ZModModule.add_add_add_cancel,
    add_comm (g (M.c f)),ZModModule.add_self]; rfl

variable [Fintype F] {t : F → Bit}

def remaining (M : Mesh V F) (t : F → Bit) (x y : V) : SimpleGraph V where
  Adj a b := M.graph.Adj a b ∧ M.rim t (spike a b) ≠ 0 ∧ s(a,b) ≠ s(x,y)
  symm := ⟨fun a b h => ⟨h.1.symm,by rw [rim_flip]; exact h.2.1,by rw [Sym2.eq_swap]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable [Fintype V]

private lemma bypass (hit : M.rim t (spike x y) ≠ 0) : (M.remaining t x y).Reachable y x := by
  by_contra miss
  let G := M.remaining t x y
  let g (a : V) : Bit := if G.Reachable a x then 1 else 0
  let w : Form V := fun z => if G.Reachable z.1 x ∧ ¬ G.Reachable z.2 x then 1 else 0
  have z : M.curl w = 0 := by
    apply curl_diff g
    intro a b _
    by_cases l : G.Reachable a x <;> by_cases r : G.Reachable b x <;>
      simp [edge_apply,w,g,l,r,ZModModule.add_self]
  have zero : M.rim t w = 0 := by simp [rim_val,z]
  rw [expansion,Finset.sum_eq_single_of_mem (x,y) (Finset.mem_univ _)] at zero
  · have one : w (x,y) = 1 := ite_eq_left ⟨Reachable.rfl,miss⟩
    rw [one,one_mul] at zero; exact hit zero
  rintro ⟨a,b⟩ _ ne
  by_cases h : M.rim t (spike a b) = 0
  · rw [h,mul_zero]
  have adj : M.graph.Adj a b := by_contra fun bad => h (no_edge bad _)
  suffices w (a,b) = 0 by rw [this,zero_mul]
  apply ite_eq_right
  rintro ⟨l,r⟩
  have diff : s(a,b) ≠ s(x,y) := by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · contradiction
    exact miss l
  have edge : G.Adj a b := ⟨adj,h,diff⟩
  exact r (edge.symm.reachable.trans l)

/-- The full edge support, not just the vertices, is specified. -/
structure Contour (M : Mesh V F) (t : F → Bit) where
  start : V
  walk : M.graph.Walk start start
  simple : walk.IsCycle
  support : ∀ a b, M.rim t (spike a b) ≠ 0 ↔ s(a,b) ∈ walk.edges

theorem Bond.contour (bond : M.Bond t) (ex : M.Exact) : Nonempty (M.Contour t) := by
  obtain ⟨x,y,hit⟩ : ∃ x y, M.rim t (spike x y) ≠ 0 := by
    by_contra! e
    exact bond.1 (same e)
  have adj : M.graph.Adj x y := by_contra fun bad => hit (no_edge bad _)
  obtain ⟨q⟩ := bypass hit
  let G := M.remaining t x y
  have sub : G ≤ M.graph := fun _ _ a => a.1
  let p : M.graph.Walk y x := q.toPath.val.mapLe sub
  have prev {a b} (h : s(a,b) ∈ p.edges) : G.Adj a b :=
    q.toPath.val.adj_of_mem_edges (by rwa [Walk.edges_mapLe_eq_edges] at h)
  let c := Walk.cons adj p
  have simple : c.IsCycle := (p.cons_isCycle_iff adj).mpr
    ⟨Walk.IsPath.mapLe sub q.toPath.property,fun h => (prev h).2.2 rfl⟩
  have vanish (w : Form V) (z : M.curl w = 0) : steps c w = 0 := by
    obtain ⟨g,k⟩ := ex w z
    rw [steps_diff g w k,ZModModule.add_self]
  obtain ⟨u,e⟩ := filling vanish
  have inc (a b) (h : s(a,b) ∈ c.edges) : M.rim t (spike a b) ≠ 0 := by
    rcases List.mem_cons.mp h with eq|h
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hit
      rwa [rim_flip]
    exact (prev h).2.1
  have eq : M.rim u = M.rim t := by
    refine (bond.2 u ?_).resolve_left ?_
    · intro a b _ off
      rw [e]; exact not_ne_iff.mp (fun h => inc _ _ ((steps_test simple _ _).mp h) off)
    intro none
    have ne := (steps_test simple x y).mpr (List.mem_cons_self ..)
    rw [← e,none] at ne; exact ne rfl
  exact ⟨x,c,simple,fun a b => by rw [← eq,e,steps_test simple]⟩

omit [Fintype V] in
theorem Contour.vertices (c : M.Contour t) (h : M.Closed) :
    M.belt t = {x | x ∈ c.walk.support.tail} := by
  ext x
  constructor
  · intro hx
    by_contra miss
    apply h.off_belt _ hx
    intro y _
    by_contra ne
    have mem : x ∈ c.walk.support := Walk.mem_support_iff_exists_mem_edges.mpr
      (.inr ⟨_,(c.support x y).mp ne,Sym2.mem_iff.mpr (.inl rfl)⟩)
    rcases (c.walk.mem_support_iff).mp mem with rfl|mem
    · exact miss (c.walk.end_mem_tail_support c.simple.not_nil)
    exact miss mem
  intro hx
  obtain ⟨e,he,xe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil c.simple.not_nil).mp
    (List.mem_of_mem_tail hx)
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp xe
  have edge := c.walk.adj_of_mem_edges he
  obtain ⟨i,j,ne,both⟩ := h.two edge
  have diff := (c.support _ _).mpr he
  rw [M.across edge.ne ne both,Ne,bit_add] at diff
  have no (b) (m : x ∈ M.inside t b) : False := diff ((m i ((both i).mpr (.inl rfl)).1).trans
    (m j ((both j).mpr (.inr rfl)).1).symm)
  exact fun H => H.elim (no _) (no _)

omit [Fintype V] in
theorem Contour.length (c : M.Contour t) (h : M.Closed) : c.walk.length = (M.belt t).ncard := by
  have e : {x | x ∈ c.walk.support.tail} = (↑c.walk.support.tail.toFinset : Set V) := by ext; simp
  rw [c.vertices h,e,ncard_coe_finset,List.toFinset_card_of_nodup c.simple.support_nodup,
    List.length_tail,Walk.length_support,Nat.add_sub_cancel]

#print axioms Bond.contour
#print axioms Contour.vertices
#print axioms Contour.length

end Diao.Mesh
end
