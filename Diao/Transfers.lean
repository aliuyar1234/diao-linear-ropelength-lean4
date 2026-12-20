module

public import Diao.Addresses
public import Diao.FaceCut

/-!
Pass from pointwise tests on a labelled surface to the three counts in
the weighted separator. An inherited end is charged in its actual slot,
using its actual point in the projection. It need not be adjacent to an
ordinary crossing. No bound on the degree of a split window is used.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Material

open Mesh (bit)
open Surgery (Sphere)

variable {D : Diagram} {g : D.Guard} (p : Material g)

def eye : Fin p.size.crossings ≃ p.active := by
  let _ : Finite p.active := (D.finite_crossings.inter_of_left _).to_subtype
  exact (Finite.equivFinOfCardEq (Nat.card_coe_set_eq p.active)).symm

def stitch : Fin p.size.ends ≃ p.Labelled :=
  (Finite.equivFinOfCardEq (by simp [Labelled,size])).symm

def centre (i) := D.upper (p.eye i)
def mark (i) := p.point (p.stitch i)

variable {V F : Type} {M : Mesh V F} {p} {l k : Material g} {t : F → Bit} {R q : ℕ}

structure Transfers (p l k : Material g) (A : Scaffold p.size M) (t : F → Bit)
    (s : Score (widths (triple p l k)) R) (sheet : s.Board → Sphere) : Prop where
  intact : ∀ i b, t (A.site i) = bit b → p.centre i ∈ (triple p l k (some b)).U
  ends : ∀ b u, ∃ i, t (A.endAt i) = bit b ∧ sheet (s.address b u) = p.mark i
  split : ∀ j, A.window (s.tower j) ∈ M.belt t
  bypass : ∀ j, A.window (s.outer j) ∈ M.inside t (bit (s.side j))

namespace Transfers

variable {A : Scaffold p.size M} {s : Score (widths (triple p l k)) R}
  {e : Stencil (triple p l k) s} (a : Transfers p l k A t s e.sheet)

include a

theorem partition : p.active ⊆ l.active ∪ k.active := by
  intro x hx
  obtain ⟨i,eq⟩ := p.eye.surjective ⟨x,hx⟩
  have mem (b) (h : t (A.site i) = bit b) : x ∈ (triple p l k (some b)).active := by
    have c := a.intact i b h
    rw [centre,eq] at c; exact ⟨hx.1,c⟩
  exact (bit_cases _).imp (mem false) (mem true)

theorem crossing (dis : Disjoint l.U k.U) (b) :
    (triple p l k (some b)).size.crossings = {i | t (A.site i) = bit b}.ncard := by
  let X := triple p l k (some b)
  have sub : X.U ⊆ p.U := by
    refine Subset.trans ?_ e.over.subset
    cases b
    · exact fun _ h => Or.inl (Or.inl h)
    exact fun _ h => Or.inl (Or.inr h)
  have range : (Subtype.val ∘ p.eye) '' {i | t (A.site i) = bit b} = X.active := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨i,hi,rfl⟩; exact ⟨(p.eye i).property.1,a.intact i b hi⟩
    rintro x ⟨hx,u⟩
    obtain ⟨i,h⟩ := p.eye.surjective ⟨x,hx,sub u⟩
    have m : p.centre i ∈ X.U := by rw [centre,h]; exact u
    refine ⟨i,?_,congrArg Subtype.val h⟩
    rcases bit_cases (t (A.site i)) with he|he <;> cases b
    · exact he
    · exact (disjoint_left.mp dis (a.intact i false he) m).elim
    · exact (disjoint_left.mp dis m (a.intact i true he)).elim
    exact he
  change X.active.ncard = _
  rw [← range,ncard_image_of_injective _ (Subtype.val_injective.comp p.eye.injective)]

theorem retained (b) : s.kept b = {i | t (A.endAt i) = bit b}.ncard := by
  let B (c) := {i | t (A.endAt i) = bit c}
  have le (c) : s.kept c ≤ (B c).ncard := by
    choose f colour at_f using a.ends c
    have unique : Injective f := fun i j eq => s.address_inj c (e.inj
      ((at_f i).trans ((congrArg p.mark eq).trans (at_f j).symm)))
    have sub : range f ⊆ B c := range_subset_iff.mpr colour
    rw [← s.old_card,← ncard_range_of_injective unique]
    exact ncard_le_ncard sub
  have total : (B false).ncard + (B true).ncard = p.size.ends := by
    have comp : B true = (B false)ᶜ := by
      ext i; rcases bit_cases (t (A.endAt i)) with h|h <;> simp [B,h,bit]
    rw [comp,ncard_add_ncard_compl,Nat.card_fin]
  have all : p.size.ends = s.kept false + s.kept true := e.old
  change s.kept b = (B b).ncard
  have := le false; have := le true
  cases b <;> omega

theorem windows (cl : M.Closed) (b) : s.passed b = (A.window ⁻¹' M.inside t (bit b)).ncard := by
  have range : s.outer '' {i | s.side i = b} = A.window ⁻¹' M.inside t (bit b) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨i,hi,rfl⟩; exact (show s.side i = b from hi) ▸ a.bypass i
    intro j hj
    rcases s.all_old j with ⟨i,rfl⟩|⟨i,rfl⟩
    · have m := a.split i
      rw [← M.on_belt] at m
      have err : none = some b := (show M.side t _ = none from m).symm.trans
        ((cl.colour _ _ _).mpr hj)
      contradiction
    exact ⟨i,Option.some.inj (((cl.colour _ _ _).mpr (a.bypass i)).symm.trans
      ((cl.colour _ _ _).mpr hj)),rfl⟩
  exact (ncard_image_of_injective _ s.outer_inj).symm.trans (congrArg ncard range)

theorem counts (cl : M.Closed) (dis : Disjoint l.U k.U) (hits : s.through = q) (b) :
    (triple p l k (some b)).size = A.counts t q b := by
  have pop := e.population b
  rw [a.retained,hits] at pop
  have win := s.child_windows b
  rw [a.windows cl] at win
  rw [Scaffold.counts,← a.crossing dis b,← pop,← win]; rfl

#print axioms partition
#print axioms counts

end Transfers
end Diao.Material
end
