module

public import Diao.Stencil

/-!
Index the inherited ends by actual points of the stencil. The two sides
of a tower occupy the two blocks of its cyclic reading, the positive
side first. The phase shift belongs to the label map, not to this test.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao.Score

open Rack

variable {h : Gate → ℕ} {R : ℕ} (s : Score h R)

abbrev Towers := {i // s.P.split i = true}
abbrev Remain (b : Bool) := {i // s.side i = b}
abbrev Old (b : Bool) := (Σ l : s.Towers, Fin (s.P.sizes b l)) ⊕
  (Σ l : s.Remain b, Fin (s.n l))

def tower (l : s.Towers) : Fin (h none) := s.serial (.inl (.inr l))
def outer (l : Fin s.j) : Fin (h none) := s.serial (.inr (l,true))

theorem outer_inj : Injective s.outer := by
  intro l k eq
  have e : (Sum.inr (l,true) : s.PortID) = .inr (k,true) :=
    s.order.unique _ _ rfl (congrArg Fin.val eq)
  exact (Prod.mk.inj (Sum.inr.inj e)).1

theorem all_old (i : Fin (h none)) : (∃ l, s.tower l = i) ∨ ∃ l, s.outer l = i := by
  obtain ⟨(b|l)|⟨l,_|_⟩,e,a⟩ := s.order.full none i i.isLt
  · contradiction
  · exact .inl ⟨l,Fin.ext a⟩
  · contradiction
  exact .inr ⟨l,Fin.ext a⟩

private lemma sum_if {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → ℕ) :
    (∑ i : {i // p i}, f i) = ∑ i, if p i then f i else 0 := by
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun i => ?_)
  · exact fun i h => ite_eq_right (fun e => h ⟨⟨i,e⟩,rfl⟩)
  exact (ite_eq_left i.property).symm

theorem old_card (b : Bool) : Nat.card (s.Old b) = s.kept b := by
  rw [Nat.card_sum,Nat.card_sigma,Nat.card_sigma]
  simp only [Nat.card_fin,kept]
  exact congrArg₂ (· + ·) (sum_if _ (s.P.sizes b)) (sum_if _ s.n)

def block (l : s.Towers) : ∀ b, Fin (s.P.sizes b l) → Fin (s.P.count (.inr l))
  | false => Fin.natAdd (s.P.right l)
  | true => Fin.castAdd (s.P.left l)

theorem block_inj (l b) : Injective (s.block l b) := by
  cases b
  · exact Fin.natAdd_injective ..
  exact Fin.castAdd_injective ..

def address (b : Bool) : s.Old b → s.Board
  | .inl ⟨l,i⟩ => s.point (.inl (.inr l)) (label (s.block l b i))
  | .inr ⟨l,i⟩ => s.point (.inr (l,true)) (label i)

theorem address_inj (b : Bool) : Injective (s.address b) := by
  rintro (⟨l,i⟩|⟨l,i⟩) (⟨k,j⟩|⟨k,j⟩) eq
  · let B := s.plate
    let p (a : s.Towers) (u : Fin (s.P.sizes b a)) :=
      B.hinge s.P (.inr a) (label (s.block a b u)) center
    have m : (p l i).val = (p k j).val := Sum.inl.inj eq
    obtain rfl : l = k := by
      by_contra ne
      exact disjoint_left.mp ((B.reference s.P).rig.apart (Sum.inr_injective.ne ne))
        (p l i).property (m.symm ▸ (p k j).property)
    have a := congrArg (fun z => (B.reference s.P).read (.inr l) z center)
      (show p l i = p l j from Subtype.ext m)
    simp only [p,hinge_read] at a
    rw [s.block_inj l b (label_inj a)]
  · cases eq
  · cases eq
  have e := Sum.inr.inj eq
  obtain rfl : l = k := Subtype.ext (Sigma.mk.inj e).1
  have v : label i = label j := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).1
  rw [label_inj v]

#print axioms old_card
#print axioms address_inj

end Diao.Score
end
