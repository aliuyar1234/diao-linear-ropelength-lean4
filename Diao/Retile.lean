module

public import Diao.Reflow

/-!
The proof that a surface chart can be used at any admissible row budget
depends only on the populations at the three pieces. The two closed
child subsets of the original sphere are unchanged.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Material.Stencil

variable {D : Diagram} {g : D.Guard} {f : Gate → Material g} {R S : ℕ}
  {s : Score (widths f) R} (e : Stencil f s)

include e

theorem fits (hs : 0 < S) (cap : ∀ w, (f w).size.ends ≤ S*S) : s.Room S := by
  refine ⟨hs,fun i => ?_⟩
  rw [e.count i]
  apply le_trans _ (cap (s.gate i))
  exact Finset.single_le_sum (f := (f (s.gate i)).n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

theorem retile (w : s.Room S) : Nonempty (Stencil f w.resize) := by
  obtain ⟨F,path,rim⟩ := w.reflow
  refine ⟨e.sheet ∘ F,e.cont.comp F.continuous,e.inj.comp F.injective,?_,?_,?_,?_⟩
  · rw [F.surjective.range_comp]; exact e.over
  · intro b; rw [F.surjective.range_comp]; exact e.narrow b
  · intro x; exact (e.path (F x)).trans (path x)
  intro i y
  rw [comp_apply,rim]
  rcases i with a|⟨l,b⟩
  · rcases a with b|l
    · exact e.tick (.inl (.inl b)) y
    exact e.tick (.inl (.inr l)) y
  exact e.tick (.inr (l,b)) y

#print axioms retile

end Diao.Material.Stencil
end
