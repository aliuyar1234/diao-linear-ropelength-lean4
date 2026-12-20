module

public import Diao.Forest

/-!
Charge all vertices on selected levels once. The remaining cost of a
fundamental cycle is at most one vertex per intermediate level on each
of its two paths. In particular an endpoint on the *next* selected level
is not charged again. Both paths are stopped at the same lower level.
-/

@[expose] public section

open Set Function
open scoped Classical

noncomputable section
namespace Diao.Mesh

def cost (J : ℕ → Prop) (j d : ℕ) := d-j-(if J d then 1 else 0) + (if J j then 0 else 1)

variable {V F : Type} {M : Mesh V F} {o x y : V} {J : ℕ → Prop} {j : ℕ}

def charged (M : Mesh V F) (o : V) (J : ℕ → Prop) := {x | J (M.graph.dist o x)}

lemma vanishes {p q a b : V} (ne : p ≠ q) (l : a ≠ p) (r : a ≠ q) :
    edge p q (spike a b) = 0 := by simp [spike_iff ne,l.symm,r.symm]

namespace Forest

variable (T : M.Forest o J)

def Stops (j : ℕ) (x : V) (A : Set V) : Prop :=
  x ∈ M.charged o J ∪ A ∧ A.ncard ≤ cost J j (M.graph.dist o x) ∧
  ∀ a ∉ M.charged o J ∪ A, ∀ (b : V) (g : V → Bit),
    (∀ z, M.graph.dist o z = j → g z = T.path (M.chief o z) (spike a b)) →
    (∀ p q, M.graph.Adj p q → j ≤ M.graph.dist o p → j ≤ M.graph.dist o q → g p = g q) →
    T.path x (spike a b) = g x

theorem at_chief (level : M.graph.dist o x = j) (root : x = M.chief o x) :
    ∃ A, T.Stops j x A := by
  by_cases h : J j
  · refine ⟨∅,Or.inl (show J (M.graph.dist o x) by rwa [level]),by simp,?_⟩
    intro a _ b g base _
    rw [base x level,← root]
  refine ⟨{x},Or.inr rfl,by simp [level,cost,h],?_⟩
  intro a _ b g base _
  rw [base x level,← root]

lemma advance {A B : Set V} (prev : T.Stops j (T.parent x) A) (ne : x ≠ o)
    (d : j ≤ M.graph.dist o (T.parent x)) (h : j ≤ M.graph.dist o x)
    (sub : A ⊆ B) (at_x : x ∈ M.charged o J ∪ B) (pay : B.ncard ≤ cost J j (M.graph.dist o x)) :
    T.Stops j x B := by
  refine ⟨at_x,pay,?_⟩
  intro a miss b g base lift
  have off : a ∉ M.charged o J ∪ A := fun ha => miss (union_subset_union_right _ sub ha)
  have l : a ≠ T.parent x := fun e => off (e ▸ prev.1)
  have r : a ≠ x := fun e => miss (e ▸ at_x)
  rw [T.next ne,LinearMap.add_apply,prev.2.2 a off b g base lift,
    vanishes (T.adj x ne).symm.ne l r,add_zero,lift _ _ (T.adj x ne).symm d h]

theorem stop (sel : J j ∨ j = 0) : ∀ x, j ≤ M.graph.dist o x → ∃ A, T.Stops j x A := by
  refine T.climb ?_ ?_
  · intro le
    exact T.at_chief (le.antisymm' (by simp)) (M.chief_root o).symm
  intro x ne ih hx
  by_cases done : M.graph.dist o x = j ∧ x = M.chief o x
  · exact T.at_chief done.1 done.2
  have dp : j ≤ M.graph.dist o (T.parent x) := by
    rcases T.step x ne with ⟨e,chief⟩|⟨_,e,_⟩
    · rcases sel with h|h
      · have no : M.graph.dist o x ≠ j := fun eq => done ⟨eq,chief (eq ▸ h)⟩
        omega
      omega
    rwa [e]
  obtain ⟨A,hA⟩ := ih dp
  have size := hA.2.1
  by_cases covered : J (M.graph.dist o x)
  · refine ⟨A,T.advance hA ne dp hx Subset.rfl (.inl covered) ?_⟩
    rcases T.step x ne with ⟨e,_⟩|⟨_,e,_⟩
    · unfold cost at *; split_ifs at * <;> omega
    rwa [← e]
  refine ⟨insert x A,T.advance hA ne dp hx (subset_insert _ _) (.inr (mem_insert _ _)) ?_⟩
  have eq := ((T.step x ne).resolve_right (fun h => covered h.1)).1
  apply (ncard_insert_le x A).trans
  unfold cost at size ⊢; split_ifs at * <;> omega

variable [Fintype V] [Fintype F]

theorem cycle_bound (h : M.Exact) (hc : M.Closed) (adj : M.graph.Adj x y)
    {t : F → Bit} (e : M.rim t = loop T.path x y) (sel : J j ∨ j = 0)
    (dx : j ≤ M.graph.dist o x) (dy : j ≤ M.graph.dist o y) :
    (M.belt t).ncard ≤ (M.charged o J).ncard +
      (cost J j (M.graph.dist o x) + cost J j (M.graph.dist o y)) := by
  obtain ⟨A,hA⟩ := T.stop sel x dx
  obtain ⟨B,hB⟩ := T.stop sel y dy
  have sub : M.belt t ⊆ M.charged o J ∪ (A ∪ B) := by
    intro a ha
    by_contra miss
    have l : a ∉ M.charged o J ∪ A := fun h => miss (union_subset_union_right _ subset_union_left h)
    have r : a ∉ M.charged o J ∪ B := fun h => miss (union_subset_union_right _ subset_union_right h)
    apply absurd ha
    apply hc.off_belt
    intro b _
    obtain ⟨g,base,lift⟩ := h.extend o j (fun z => T.path (M.chief o z) (spike a b))
      (fun _ _ q l r => by rw [same_chief q (l.trans r.symm)])
    have nx : a ≠ x := fun eq => l (eq ▸ hA.1)
    have ny : a ≠ y := fun eq => r (eq ▸ hB.1)
    rw [e,loop_val,hA.2.2 _ l _ _ base lift,hB.2.2 _ r _ _ base lift,lift _ _ adj dx dy,
      ZModModule.add_self,vanishes adj.ne nx ny,add_zero]
  exact (ncard_le_ncard sub).trans ((ncard_union_le ..).trans
    (Nat.add_le_add_left ((ncard_union_le ..).trans (Nat.add_le_add hA.2.1 hB.2.1)) _))

end Forest

#print axioms Forest.cycle_bound

end Diao.Mesh
end
