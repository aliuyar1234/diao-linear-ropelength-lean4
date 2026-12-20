module

public import Diao.Levels

/-!
On a selected level move first towards a single chosen exit per horizontal
component. Everywhere else use a predecessor at the preceding level. This
gives a tree with paths to the root, including at the chosen exits.
-/

@[expose] public section

open Set Function SimpleGraph
open scoped Classical

noncomputable section
namespace Diao.Mesh

variable {V F : Type} (M : Mesh V F) (o : V)

def lengthTo (x : V) := (M.rings o).dist x (M.chief o x)

lemma chief_level (x : V) : M.graph.dist o x = M.graph.dist o (M.chief o x) :=
  on_walk (G := M.rings o) (M.graph.dist o) (fun _ _ h => h.2) (M.to_chief o x)

lemma chief_root : M.chief o o = o := M.conn.dist_eq_zero_iff.mp
  (by rw [← M.chief_level,SimpleGraph.dist_self]) |>.symm

structure Forest (J : ℕ → Prop) where
  parent : V → V
  adj : ∀ x, x ≠ o → M.graph.Adj x (parent x)
  step : ∀ x, x ≠ o →
    (M.graph.dist o (parent x)+1 = M.graph.dist o x ∧ (J (M.graph.dist o x) → x = M.chief o x)) ∨
    (J (M.graph.dist o x) ∧ M.graph.dist o (parent x) = M.graph.dist o x ∧
      M.lengthTo o (parent x) < M.lengthTo o x)

theorem forest (J : ℕ → Prop) : Nonempty (M.Forest o J) := by
  have each (x) : ∃ y, x ≠ o → M.graph.Adj x y ∧
      ((M.graph.dist o y+1 = M.graph.dist o x ∧ (J (M.graph.dist o x) → x = M.chief o x)) ∨
       (J (M.graph.dist o x) ∧ M.graph.dist o y = M.graph.dist o x ∧ M.lengthTo o y < M.lengthTo o x)) := by
    by_cases e : x = o
    · exact ⟨x,fun h => (h e).elim⟩
    by_cases w : J (M.graph.dist o x) → x = M.chief o x
    · obtain ⟨y,a,low⟩ := M.lower o e
      exact ⟨y,fun _ => ⟨a,.inl ⟨low,w⟩⟩⟩
    push Not at w
    obtain ⟨y,a,lt⟩ := step_towards (M.to_chief o x) w.2
    refine ⟨y,fun _ => ⟨a.1,.inr ⟨w.1,a.2.symm,?_⟩⟩⟩
    rw [lengthTo,← same_chief a.1 a.2]; exact lt
  choose p hp using each
  exact ⟨p,fun x e => (hp x e).1,fun x e => (hp x e).2⟩

variable {M o} {J : ℕ → Prop} (T : M.Forest o J)

namespace Forest

lemma down {x : V} (hx : x ≠ o) : Prod.Lex (· < ·) (· < ·)
    (M.graph.dist o (T.parent x),M.lengthTo o (T.parent x))
    (M.graph.dist o x,M.lengthTo o x) := by
  rw [Prod.lex_def]
  rcases T.step x hx with ⟨e,_⟩|⟨_,e,g⟩
  · exact .inl (e ▸ Nat.lt_succ_self _)
  exact .inr ⟨e,g⟩

theorem climb {p : V → Prop} (root : p o)
    (step : ∀ x, x ≠ o → p (T.parent x) → p x) (x : V) : p x := by
  by_cases h : x = o
  · exact h ▸ root
  exact step x h (climb root step (T.parent x))
termination_by (M.graph.dist o x,M.lengthTo o x)
decreasing_by exact T.down h

def path (x : V) : Chain V :=
  if _h : x = o then 0 else path (T.parent x) + edge (T.parent x) x
termination_by (M.graph.dist o x,M.lengthTo o x)
decreasing_by exact T.down _h

lemma root_path : T.path o = 0 := by rw [path,dite_eq_left rfl]

lemma next {x} (h : x ≠ o) : T.path x = T.path (T.parent x) + edge (T.parent x) x := by
  rw [path,dite_eq_right h]

lemma collapsed {x} (h : x ≠ o) : loop T.path (T.parent x) x = 0 := by
  rw [loop,T.next h,← add_assoc,ZModModule.add_self,zero_add,ZModModule.add_self]

lemma primitive (ex : M.Exact) {w : Form V} (eq : M.curl w = 0) :
    ∃ g : V → Bit, (∀ x y, M.graph.Adj x y → edge x y w = g x + g y) ∧
      ∀ x, T.path x w = g o + g x := by
  obtain ⟨g,k⟩ := ex _ eq
  refine ⟨g,k,T.climb ?_ ?_⟩
  · rw [root_path,ZModModule.add_self]; rfl
  intro x hx ih
  rw [T.next hx,LinearMap.add_apply,ih,k _ _ (T.adj x hx).symm,ZModModule.add_add_add_cancel]

theorem paths (h : M.Exact) : M.Paths T.path := by
  constructor
  · intro x y a w z
    obtain ⟨g,k,e⟩ := T.primitive h z
    rw [loop_val,e,e,k _ _ a,add_comm (g o) (g x),ZModModule.add_add_add_cancel,ZModModule.add_self]
  intro x y _ ne
  refine T.climb ?_ ?_
  · rw [root_path]; rfl
  intro z hz ih
  have no : ¬ ((T.parent z = x ∧ z = y) ∨ (T.parent z = y ∧ z = x)) := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ne (T.collapsed hz)
    exact ne ((reverse ..).trans (T.collapsed hz))
  rw [T.next hz,LinearMap.add_apply,ih,spike_iff (T.adj z hz).symm.ne,ite_eq_right no,add_zero]

end Forest

#print axioms forest
#print axioms Forest.paths

end Diao.Mesh
end
