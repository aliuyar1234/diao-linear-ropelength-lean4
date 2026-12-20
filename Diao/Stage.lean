module

public import Diao.Score

/-!
Realize every score on the central stage. All bypasses can use the
positive range of y, since both families together have at most as many
members as there are parent windows. Their ranks need not be related
to the positions of the splits in the ledger.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao.Score

open Rack

variable {R : ℕ} {h : Gate → ℕ} (s : Score h R) (a d : Roll) (p : Pose)

def spot (i : Fin s.j) := 3*spanOf (h none) R + 100*L R*i.val

lemma spot_bound (i : Fin s.j) :
    |s.spot i| ∈ Icc (3*spanOf (h none) R) (4*spanOf (h none) R) := by
  have bound : (i.val:ℝ) ≤ h none := by exact_mod_cast i.isLt.le.trans s.stays
  have w : 0 < L R := by linarith [s.plate.scale]
  have e := mul_nonneg w.le (Nat.cast_nonneg (α := ℝ) i.val)
  have b : 0 < spanOf (h none) R := by unfold spanOf; positivity
  rw [spot,abs_of_pos (by positivity)]
  refine ⟨by linarith,?_⟩
  unfold spanOf
  linarith [mul_le_mul_of_nonneg_left bound w.le,mul_nonneg w.le (Nat.cast_nonneg (α := ℝ) (h none))]

lemma spots : Pitch (L R) s.spot := by
  intro i j ne
  unfold spot
  rw [add_sub_add_left_eq_sub]
  exact Lineup.pitch (by linarith [s.plate.scale]) (by linarith [s.plate.scale])
    (Fin.val_ne_of_ne ne)

def turn : s.P.Socket → Roll
  | .inl _ => ⟨false,true⟩
  | .inr l => d.tower (p (s.rank (.inl (.inr l))))

def wanted (i : s.P.Socket) := Stamp.face (s.P.count i) (s.turn d p i) (s.forward i) (s.gapAt i)

def readings : s.Reading := fun i => Stamp.rename (s.turn d p i) (s.forward i) (s.gapAt i)

theorem directions (i : s.P.Socket) : Sense (s.forward i) (s.gapAt i) (s.readings d p i) :=
  Stamp.orientation ..

theorem width (i : s.P.Socket) : (s.wanted d p i).S ≤ L R := Stamp.fit s.positive (s.size i)

theorem mouths (i : s.P.Socket) : (s.wanted d p i).S ≤ (s.plate.mouth s.P i).S := by
  refine (s.width d p i).trans ?_
  cases i
  · change L R ≤ spanOf (h none) R; linarith [s.plate.scale]
  exact le_rfl

def fan : Fan s.plate s.P (s.wanted d p) := (Fan.exists_of_size (s.mouths d p)).some

def upperPose (l : Fin s.j) := p (s.rank (.inr (l,true)))

def bypass (l : Fin s.j) : Bypass (spanOf (h none) R) (L R) where
  b := s.side l
  y := s.spot l
  n := s.n l
  panel := Stamp.channel d (s.upperPose p l) (s.side l) (Stamp.fit s.positive (s.small l))
  site := s.spot_bound l
  large := s.plate.scale.1
  wide := s.plate.scale.2

def mounted : Stand (spanOf (h none) R) (L R) s.PortID s.Bundle :=
  ((s.fan d p).deck (s.width d p) (s.bypass d p) s.spots).flag s.gate
    (by intro i; cases i <;> rfl)

theorem stocked : Stocked (s.mounted d p) := by
  rw [mounted,Stand.flag_eq]; exact (s.fan d p).stocked (s.width d p) (s.bypass d p) s.spots

theorem sockets : (s.mounted d p).socket = s.socket := rfl

theorem traces : (s.mounted d p).ink = s.sketch := rfl

def convert : ∀ i, Cuff (s.count i) ≃ Cuff (((s.mounted d p).port i).n)
  | .inl _ => Equiv.refl _
  | .inr _ => Equiv.refl _

theorem terminal_eq (i : s.PortID) (z : Cuff (s.count i)) :
    (s.mounted d p).last i (s.convert d p i z).1 (s.convert d p i z).2 = s.terminal i z := by
  rcases i with i|⟨l,b⟩
  · exact (s.mounted d p).last_at (.inl i) z.1 z.2 (s.joint (.inl i) z)
      ((s.fan d p).hinge_out (s.width d p) i z.1 z.2)
  exact (s.mounted d p).last_at (.inr (l,b)) z.1 z.2 (s.joint (.inr (l,b)) z)
    ((s.bypass d p l).terminal b z.1 z.2)

def ask : s.PortID → Roll
  | .inl (.inl i) => a.cap i
  | .inl (.inr l) => p (s.rank (.inl (.inr l)))
  | .inr (l,_) => (a.pass (s.side l)).after (d.rev.after (s.upperPose p l))

theorem in_frame {f : Gate → Pose} (top : f none = p)
    (sides : ∀ i, s.gate i ≠ none → f (s.gate i) (s.rank i) = s.ask a d p i)
    (i : s.PortID) (z : Cuff (s.count i)) :
    viewed a d (s.gate i) (((s.mounted d p).port i).panel.map (s.convert d p i z)) =
      (f (s.gate i) (s.rank i)).flat (emboss (s.token (s.readings d p) i z)) := by
  rcases i with i|⟨l,b⟩
  · refine (congrArg (viewed a d (door s.P i)) ((s.fan d p).profile (s.width d p) i z)).trans ?_
    cases i with
    | inl i =>
      rw [sides _ (by exact Option.some_ne_none i)]
      exact Stamp.cap_eq a i z
    | inr j =>
      rw [show s.gate (.inl (.inr j)) = none from rfl,top]
      exact Stamp.tower_eq d (p (s.rank (.inl (.inr j)))) (s.start j) z
  cases b
  · rw [sides _ (by exact Option.some_ne_none (s.side l))]
    exact Stamp.channel_start a d (s.upperPose p l) (s.side l)
      (Stamp.fit s.positive (s.small l)) z
  rw [show s.gate (.inr (l,true)) = none from rfl,top]
  exact Stamp.channel_end d (s.upperPose p l) (s.side l) (Stamp.fit s.positive (s.small l)) z

#print axioms stocked
#print axioms terminal_eq
#print axioms in_frame

end Diao.Score
end
