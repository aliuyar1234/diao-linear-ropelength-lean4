module

public import Diao.Unroll

/-!
Read the two populations and the number of surviving windows from the
actual port list. A common slot contributes two new ends per track;
a split slot or a bypass contributes each old end exactly once.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao.Score

open Rack

variable {h : Gate → ℕ} {R : ℕ} (s : Score h R)

def serial (i) : Fin (h (s.gate i)) := ⟨s.rank i,s.order.bound i⟩

theorem by_gate (f : ∀ g, Fin (h g) → ℕ) (W : s.PortID → ℕ)
    (agree : ∀ i, W i = f (s.gate i) (s.serial i)) (g) :
    ∑ j, f g j = ∑ i, if s.gate i = g then W i else 0 := by
  let v (j : Fin (h g)) := (s.order.full g j j.isLt).choose
  have at_v (j) : s.gate (v j) = g ∧ s.rank (v j) = j := (s.order.full g j j.isLt).choose_spec
  have inj : Injective v := fun i j e => Fin.ext
    ((at_v i).2.symm.trans ((congrArg s.rank e).trans (at_v j).2))
  refine Fintype.sum_of_injective v inj _ _ ?_ ?_
  · intro i miss
    refine ite_eq_right fun e => miss ?_
    let j := (s.serial i).cast (congrArg h e)
    exact ⟨j,s.order.unique (v j) i ((at_v j).1.trans e.symm) (at_v j).2⟩
  intro j
  rw [ite_eq_left (at_v j).1,agree]
  have eq {i} (e : s.gate i = g) (k : s.rank i = j) : f g j = f (s.gate i) (s.serial i) := by
    subst g
    rw [show j = s.serial i from Fin.ext k.symm]
  exact eq (at_v j).1 (at_v j).2

def through := ∑ i, if s.P.split i then 0 else s.P.left i

def passed (b : Bool) := {i | s.side i = b}.ncard

def kept (b : Bool) :=
  (∑ i, if s.P.split i then s.P.sizes b i else 0) + ∑ l, if s.side l = b then s.n l else 0

theorem child_windows (b : Bool) : h (some b) = s.passed b + 1 := by
  classical
  have e := s.by_gate (fun _ _ => 1) (fun _ => 1) (fun _ => rfl) (some b)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type] at e
  have a : s.passed b = ∑ l, if s.side l = b then 1 else 0 := by
    rw [passed,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp
  rw [a,add_comm]
  simp only [Fintype.sum_bool] at e
  cases b <;> simpa [gate,allocation,door] using e

theorem passed_le (b : Bool) : s.passed b ≤ h none := by
  have q := ncard_le_card {i | s.side i = b}
  rw [Nat.card_fin] at q
  exact q.trans s.stays

theorem child_ends (b : Bool) :
    (∑ i, if s.gate i = some b then s.count i else 0) = s.kept b + s.through := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have e : (∑ i, s.P.sizes b i) = (∑ i, if s.P.split i then s.P.sizes b i else 0) + s.through := by
    rw [through,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases u : s.P.split i
    · cases b <;> simp [Ledger.sizes,s.P.matchOrd i u]
    simp
  rw [kept,add_right_comm _ _ s.through,← e]
  cases b <;> simp [gate,allocation,door,count,Ledger.count]

theorem parent_ends :
    (∑ i, if s.gate i = none then s.count i else 0) = s.kept false + s.kept true := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [gate,allocation,door,Fintype.sum_bool,count,Ledger.count,Sum.elim_inl,Sum.elim_inr,
    reduceCtorEq,ite_true,ite_false,Bool.false_eq_true,Finset.sum_const_zero,zero_add,add_zero]
  rw [kept,kept,add_add_add_comm,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  congr 1
  · refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro i miss
      simp [show s.P.split i ≠ true from fun h => miss ⟨⟨i,h⟩,rfl⟩]
    intro i
    simp [i.property,Ledger.sizes,add_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases s.side i <;> simp

#print axioms child_windows
#print axioms child_ends
#print axioms parent_ends

end Diao.Score
end
