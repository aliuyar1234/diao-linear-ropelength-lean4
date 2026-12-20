module

public import Diao.Samples

/-!
The window counts alone determine which grid sizes are allowed. Construct
the new board and match each of the marked points at every opening.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao

open Rack

variable {h : Gate → ℕ} {R S : ℕ} {s : Score h R}

structure Score.Room (s : Score h R) (S : ℕ) : Prop where
  pos : 0 < S
  cap : ∀ i, s.count i ≤ S*S

namespace Score.Room

variable (w : s.Room S)

include w in
theorem row (b j) : s.P.sizes b j ≤ S*S := by
  apply le_trans _ (show ∑ l, s.P.sizes b l ≤ S*S from w.cap (.inl (.inl b)))
  exact Finset.single_le_sum (f := s.P.sizes b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

def resize : Score h S where
  positive := w.pos
  t := s.t
  splits := s.splits
  j := s.j
  stays := s.stays
  P := s.P.regrid w.row
  side := s.side
  n := s.n
  rank := s.rank
  order := s.order
  size a := w.cap (.inl a)
  small l := w.cap (.inr (l,true))
  start := s.start

theorem available : Nonempty (s.plate.Respace w.resize.plate) := by
  have a : 0 < L S := w.resize.plate.size
  have b : 0 < L R := s.plate.size
  have r : L S = (L S/L R)*L R := (div_mul_cancel₀ _ b.ne').symm
  refine sync _ _ (div_pos a b) r ?_ ?_
  · unfold spanOf; rw [mul_left_comm,← r]
  intro j
  change 100 * L S * (j.val-s.t:ℝ) = (L S/L R) * (100 * L R * (j.val-s.t:ℝ))
  rw [← mul_assoc (L S/L R),mul_left_comm (L S/L R),← r]

variable (e : s.plate.Respace w.resize.plate)

def changeGrid : s.Board ≃ₜ w.resize.Board :=
  (e.skins s.P w.row).sumCongr (Homeomorph.refl s.Outer)

theorem path (x) : w.changeGrid e x ∈ w.resize.path ↔ x ∈ s.path := by
  rcases x with x|x
  · exact e.path s.P w.row x
  rfl

private theorem grow_line (b : Bool) (j : Fin (2*s.t+1)) (i : Fin (s.P.sizes b j))
    {x y} (eq : y = e.a*x) : e.grow (rail (signed b x) (s.plate.atY j i)) =
      rail (signed b y) (w.resize.plate.atY j i) := by
  ext a; fin_cases a
  · change e.a * signed b x = signed b y
    cases b <;> simp [signed,eq]
  · exact e.tracks j i (i.isLt.trans_le (s.P.cap b j)) (i.isLt.trans_le (w.row b j))
  exact mul_zero _

theorem letters (a : s.P.Socket) (i : Fin (s.P.count a)) :
    e.grow (s.plate.letter s.P a i) = w.resize.plate.letter w.resize.P a i := by
  cases a with
  | inl b =>
    let N := s.P.sizes b
    obtain ⟨u,h⟩ := (enumeration N).symm.surjective i
    let j := (ofLex u).1
    let l := (ofLex u).2
    subst i
    erw [s.plate.long_letter s.P b j l,w.resize.plate.long_letter w.resize.P b j l]
    exact w.grow_line e b j l e.wide
  | inr l =>
    have both (b) (j : Fin (s.P.sizes b l)) :
        e.grow (s.plate.letter s.P (.inr l) (s.block l b j)) =
          w.resize.plate.letter w.resize.P (.inr l) (w.resize.block l b j) := by
      erw [s.hole l b j,w.resize.hole l b j]
      exact w.grow_line e b l (rowNo b j) e.scales
    exact Fin.addCases (both true) (both false) i

#print axioms available
#print axioms letters

end Score.Room
end Diao
end
