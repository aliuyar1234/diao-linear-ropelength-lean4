module

public import Diao.Hinge

/-!
A score describes the *source* of one cut. A slot in an ordinary interval
has only a common list. At a split disk it has two lists and one outgoing
circle; unsplit disks give independent annuli. There are no child boxes,
targets, speeds, embedding bounds or routing instructions in `Score.Fills`.
-/

@[expose] public section

open Function
open Set hiding center

noncomputable section
namespace Diao

open Rack

variable {R k j : ℕ} {h : Gate → ℕ}

def allocation (P : Ledger R k) (side : Fin j → Bool) : Fan.Index P (Fin j) → Gate :=
  Sum.elim (door P) (fun q => if q.2 then none else some (side q.1))

structure Score (h : Gate → ℕ) (R : ℕ) where
  positive : 0 < R
  t : ℕ
  splits : t ≤ h none
  j : ℕ
  stays : j ≤ h none
  P : Ledger R (2*t+1)
  side : Fin j → Bool
  n : Fin j → ℕ
  rank : Fan.Index P (Fin j) → ℕ
  order : Ranking (allocation P side) h rank
  size : ∀ a, P.count a ≤ R*R
  small : ∀ l, n l ≤ R*R
  start : ∀ l : {i // P.split i = true}, Fin (P.count (.inr l) + 1)

def spanOf (H R : ℕ) : ℝ := 1000*((H:ℝ)+2)*L R

namespace Score

variable (s : Score h R)

def plate : Rack R (2*s.t+1) (spanOf (h none) R) := Rack.make s.positive s.splits

abbrev PortID := Fan.Index s.P (Fin s.j)

def gate := allocation s.P s.side

def count : s.PortID → ℕ := Sum.elim (s.P.count) (fun q => s.n q.1)

abbrev Bundle := s.plate.Hub s.P ⊕ Σ l, Label (s.n l) × unitInterval

theorem compact : CompactSpace s.Bundle := by
  let _ := s.plate.compact_hub s.P
  let _ : ∀ l, CompactSpace (Label (s.n l)) := fun l => by
    let _ : Fact (0 < Belt.period (s.n l)) := ⟨Belt.pos _⟩
    unfold Label; infer_instance
  unfold Bundle; infer_instance

def sketch : Set s.Bundle := {x | Sum.elim (fun x => x ∈ s.plate.drawing s.P)
  (fun z : Σ l, Label (s.n l) × unitInterval => z.2.1 ∈ range label) x}

def cuff : s.PortID → Set s.Bundle :=
  Sum.elim (fun a => Sum.inl '' range (s.plate.lip s.P a))
    (fun q => (fun x => Sum.inr ⟨q.1,x⟩) '' range (fun x => (x,Bypass.atEnd q.2)))

def socket (g) := ⋃ i : {i // s.gate i = g}, s.cuff i.val

def base : ∀ i, Cuff (s.count i) → s.Bundle
  | .inl a, z => .inl (s.plate.lip s.P a (s.plate.hinge s.P a z.1 z.2))
  | .inr (l,b), z => .inr ⟨l,z.1,Bypass.atEnd b⟩

theorem base_in (i : s.PortID) (z : Cuff (s.count i)) : s.base i z ∈ s.cuff i := by
  rcases i with a|⟨l,b⟩
  · exact ⟨_,mem_range_self (s.plate.hinge s.P a z.1 z.2),rfl⟩
  exact ⟨_,mem_range_self z.1,rfl⟩

def joint (i : s.PortID) (z : Cuff (s.count i)) : s.socket (s.gate i) :=
  ⟨s.base i z,mem_iUnion.mpr ⟨⟨i,rfl⟩,s.base_in i z⟩⟩

def terminal (i : s.PortID) (z : Cuff (s.count i)) :=
  (Flanges.collar s.socket (s.gate i) (s.joint i z) 1,z.2)

abbrev Chart (C : Set Space) := Concourse.CoreSource C s.socket s.sketch

abbrev Reading := ∀ a, Cuff (s.P.count a) ≃ₜ Cuff (s.P.count a)

def forward : s.P.Socket → Bool
  | .inl b => b
  | .inr _ => false

def gapAt : ∀ a, Fin (s.P.count a + 1)
  | .inl _ => 0
  | .inr l => s.start l

def token (α : s.Reading) : ∀ i, Cuff (s.count i) → Tag
  | .inl a, z => ⟨s.P.count a,α a z⟩
  | .inr (l,_), z => ⟨s.n l,z⟩

def Marks {C : Set Space} (F : s.Chart C) (r : Gate → Roster) (α : s.Reading) : Prop :=
  ∀ i x v, r (s.gate i) (s.rank i) x v ↔
    ∃ z, F.labelAt x (s.terminal i z) ∧ v = s.token α i z

/-- The prescribed seam relation includes all labels, also on an empty
circle. The two child overlaps are specified in the original diagram,
before either child is laid out. A turn of a whole collar is permitted. -/
def Fills (C : Set Space) (U : Gate → Set Space) (r : Gate → Roster) : Prop :=
  ∀ α : s.Reading, (∀ a, Sense (s.forward a) (s.gapAt a) (α a)) →
  ∃ F : s.Chart C, U (some false) ∪ U (some true) ∪ F.src = U none ∧
    (∀ b, U (some b) ∩ F.src ⊆ contacts (r (some b)) (h (some b))) ∧ s.Marks F r α

end Score

#print axioms Score.base_in
#print axioms Score.compact

end Diao
end
