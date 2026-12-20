module

public import Diao.Direct

/-!
Use the very same cut for the counts and the source charts. In particular
the two new windows, all the unsplit ones, and the parent terminal data
cannot be chosen afresh after the induction returns the child tiles.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao

structure Theater (D : Diagram) where
  Piece : Type
  root : Piece
  size : Piece → Counts
  initial : size root = ⟨D.n,0,0⟩
  src : Piece → Set Space
  whole : src root = univ
  lift : Space → ℝ
  continuous : ContinuousOn lift D.knot
  over : D.KeepsOver lift
  roster : Piece → Roster

lemma CycleCut.windows {s : Counts} {V : Type} (d : CycleCut s V) (i) :
    (d.child i).windows ≤ s.windows+1 := by
  have le := (d.c.strict d.c.window i).ncard_le_card
  rw [Nat.card_fin] at le
  exact Nat.add_le_add_right le _

namespace Theater

variable {D : Diagram} (S : Theater D)

def strands := D.resolution S.lift

def cut (p l k : S.Piece) : Prop :=
  let f := triple p l k
  Disjoint (S.src l) (S.src k) ∧
  (∀ g, (S.size (f g)).windows ≤ (S.size p).windows+1) ∧
  ∀ R : ℕ, 0 < R → (∀ g, (S.size (f g)).ends ≤ R*R) →
    ∃ s : Score (fun g => (S.size (f g)).windows) R,
      s.Fills S.strands (S.src ∘ f) (S.roster ∘ f)

def atlas (δ : ℝ) : Atlas D where
  Piece := S.Piece
  root := S.root
  size := S.size
  initial := S.initial
  cut := S.cut
  src := S.src
  whole := S.whole
  split h := h.1
  lift := S.lift
  continuous := S.continuous
  over := S.over
  Request _ _ _ := Bool × Pose
  accepts {p m b} q X := X.Shows S.strands δ (faceOf (S.roster p) (S.size p) m b q.1 q.2)

variable {δ A M : ℝ}

def view : (S.atlas δ).Boundaries := fun {p m b} q =>
  faceOf (S.roster p) (S.size p) m b q.1 q.2

theorem start : Nonempty ((S.atlas δ).Request (S.atlas δ).root D.n
    (cube ((A:ℝ)*(D.n:ℝ)^(1/3:ℝ)))) := ⟨false,fun _ => ⟨false,true⟩⟩

theorem casts : (S.atlas δ).Casts A M δ := by
  refine ⟨S.view,fun _ _ => Iff.rfl,?_⟩
  intro p l k m b c u v node _ spec bc su sv _ _ put left right q
  obtain ⟨_,more,fill⟩ := spec
  obtain ⟨pos,hp⟩ := node.population le_rfl
  have all (g : Gate) : (S.size (triple p l k g)).ends ≤ rows m * rows m := by
    rcases g with _|(_|_)
    · exact hp
    · exact (left.population le_rfl).2.trans (Nat.mul_le_mul su.2.2.2 su.2.2.2)
    exact (right.population le_rfl).2.trans (Nat.mul_le_mul sv.2.2.2 sv.2.2.2)
  obtain ⟨s,ok⟩ := fill _ pos all
  obtain ⟨x,y,h⟩ := ok.cast (n := S.size ∘ triple p l k) more bc su sv put.gap q.1 q.2
  exact ⟨(true,x),(false,y),h⟩

end Theater

#print axioms CycleCut.windows
#print axioms Theater.casts

end Diao
end
