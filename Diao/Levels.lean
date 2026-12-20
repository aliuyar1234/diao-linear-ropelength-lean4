module

public import Diao.Triangle

/-!
Breadth-first levels. One component above level j cannot attach to
two different components of the graph *within* level j. Extend a colour
on that level constantly upwards: the jumps across the lower frontier
are a cocycle, hence a gradient. No bound on vertex degrees is needed.
-/

@[expose] public section

open Set Function SimpleGraph
open scoped Classical

noncomputable section
namespace Diao.Mesh

variable {V F : Type} {M : Mesh V F} {x y o : V} {j : ℕ}

lemma step_towards {G : SimpleGraph V} (path : G.Reachable x y) (ne : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.dist z y < G.dist x y := by
  obtain ⟨p,hp⟩ := path.exists_walk_length_eq_dist
  cases p with
  | nil => contradiction
  | cons a q => exact ⟨_,a,(dist_le q).trans_lt (hp ▸ Nat.lt_succ_self _)⟩

def rings (M : Mesh V F) (o : V) : SimpleGraph V where
  Adj x y := M.graph.Adj x y ∧ M.graph.dist o x = M.graph.dist o y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def chief (M : Mesh V F) (o x : V) :=
  (show ∃ y, (M.rings o).connectedComponentMk x = (M.rings o).connectedComponentMk y from
    ⟨x,rfl⟩).choose

lemma to_chief (M : Mesh V F) (o x : V) : (M.rings o).Reachable x (M.chief o x) :=
  ConnectedComponent.exact (Classical.choose_spec (show ∃ y,
    (M.rings o).connectedComponentMk x = (M.rings o).connectedComponentMk y from ⟨x,rfl⟩))

lemma same_chief (a : M.graph.Adj x y) (e : M.graph.dist o x = M.graph.dist o y) :
    M.chief o x = M.chief o y := by
  have p := ConnectedComponent.sound (G := M.rings o) (v := x) (w := y)
    (Adj.reachable ⟨a,e⟩)
  unfold chief
  congr 1
  simp only [p]

lemma lower (M : Mesh V F) (o : V) (ne : x ≠ o) :
    ∃ y, M.graph.Adj x y ∧ M.graph.dist o y + 1 = M.graph.dist o x := by
  obtain ⟨y,a,l⟩ := step_towards (M.conn x o) ne
  rw [dist_comm,dist_comm (u := x)] at l
  exact ⟨y,a,by have := a.diff_dist_adj (u := o); omega⟩

def jump (M : Mesh V F) (o : V) (j : ℕ) (k : V → Bit) : Form V :=
  fun z => if M.graph.dist o z.1 < j ∧ j ≤ M.graph.dist o z.2 then k z.2 else 0

lemma jump_same (k : V → Bit) (e : M.graph.dist o x < j ↔ M.graph.dist o y < j) :
    edge x y (M.jump o j k) = 0 := by
  rw [edge_apply]; simp only [jump]; split_ifs <;> first | omega | rfl

lemma jump_across (k : V → Bit) (l : M.graph.dist o x < j) (r : j ≤ M.graph.dist o y) :
    edge x y (M.jump o j k) = k y := by
  simp [edge_apply,jump,l,r,r.not_gt]

lemma crossing (a : M.graph.Adj x y) (l : M.graph.dist o x < j) (r : ¬M.graph.dist o y < j) :
    M.graph.dist o y = j := by have := a.diff_dist_adj (u := o); omega

lemma curl_jump (k : V → Bit) (same : ∀ x y, M.graph.Adj x y → M.graph.dist o x = j →
    M.graph.dist o y = j → k x = k y) : M.curl (M.jump o j k) = 0 := by
  funext f
  rw [curl_val]
  let l (x : V) := M.graph.dist o x < j
  have cross {x y} (a : M.graph.Adj x y) (hx : l x) (hy : ¬ l y) := crossing a hx hy
  have down {x y} (hx : ¬ l x) (hy : l y) : edge x y (M.jump o j k) = k x := by
    rw [flip]; exact jump_across k hy (not_lt.mp hx)
  change _ = (0:Bit)
  have ab := M.ab f
  have bc := M.bc f
  have ca := M.ca f
  by_cases a : l (M.a f) <;> by_cases b : l (M.b f) <;> by_cases c : l (M.c f)
  · rw [jump_same k (iff_of_true a b),jump_same k (iff_of_true b c),jump_same k (iff_of_true c a)]; rfl
  · rw [jump_same k (iff_of_true a b),jump_across k b (not_lt.mp c),down c a,zero_add,ZModModule.add_self]
  · rw [jump_across k a (not_lt.mp b),down b c,jump_same k (iff_of_true c a),add_zero,ZModModule.add_self]
  · rw [jump_across k a (not_lt.mp b),jump_same k (iff_of_false b c),down c a,add_zero,bit_add]
    exact same _ _ bc (cross ab a b) (cross ca.symm a c)
  · rw [down a b,jump_same k (iff_of_true b c),jump_across k c (not_lt.mp a),add_zero,ZModModule.add_self]
  · rw [down a b,jump_across k b (not_lt.mp c),jump_same k (iff_of_false c a),add_zero,bit_add]
    exact same _ _ ca.symm (cross ab.symm b a) (cross bc b c)
  · rw [jump_same k (iff_of_false a b),down b c,jump_across k c (not_lt.mp a),zero_add,bit_add]
    exact same _ _ ab.symm (cross bc.symm c b) (cross ca c a)
  rw [jump_same k (iff_of_false a b),jump_same k (iff_of_false b c),jump_same k (iff_of_false c a)]; rfl

theorem Exact.extend (h : M.Exact) (o : V) (j : ℕ) (k : V → Bit)
    (same : ∀ x y, M.graph.Adj x y → M.graph.dist o x = j → M.graph.dist o y = j → k x = k y) :
    ∃ g : V → Bit, (∀ x, M.graph.dist o x = j → g x = k x) ∧
      ∀ x y, M.graph.Adj x y → j ≤ M.graph.dist o x → j ≤ M.graph.dist o y → g x = g y := by
  by_cases pos : j = 0
  · exact ⟨fun _ => k o,fun x e => congrArg k (M.conn.dist_eq_zero_iff.mp (e.trans pos)),
      fun _ _ _ _ _ => rfl⟩
  obtain ⟨f,hf⟩ := h _ (curl_jump k same)
  have low (x) (hx : M.graph.dist o x < j) : f x = f o := by
    induction x using (measure (M.graph.dist o)).wf.induction with
    | h x ih =>
      by_cases e : x = o
      · rw [e]
      obtain ⟨y,a,hp⟩ := M.lower o e
      have hy : M.graph.dist o y < j := by omega
      have eq := bit_add.mp ((hf x y a).symm.trans (jump_same k (iff_of_true hx hy)))
      exact eq.trans (ih y (show M.graph.dist o y < M.graph.dist o x by omega) hy)
  refine ⟨fun x => f o + f x,?_,?_⟩
  · intro x e
    obtain ⟨y,a,hp⟩ := M.lower o (x := x) (fun eq => pos (e.symm.trans (M.conn.dist_eq_zero_iff.mpr eq.symm)))
    have hy : M.graph.dist o y < j := by omega
    change f o + f x = k x
    rw [← low y hy,← hf _ _ a.symm,jump_across k hy e.ge]
  intro x y a hx hy
  exact congrArg (f o + ·) (bit_add.mp ((hf _ _ a).symm.trans
    (jump_same k (iff_of_false hx.not_gt hy.not_gt))))

#print axioms curl_jump
#print axioms Exact.extend

end Diao.Mesh
end
