module

public import Diao.Relabel

/-!
Set the three rows in the frames of the *actual* destination boxes.
The slide near each end works for either choice of transverse axis. No
additional length is needed to turn a line of sites in its own plane.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao

variable {I X : Type} [TopologicalSpace X] {D w G : ℝ} {S : Stand D w I X}

structure Lineup where
  count : ℕ
  width : ℝ
  print : ℕ → Space → Point → Prop

namespace Lineup

variable (q : Lineup)

def spot (j : ℕ) := 100*q.width*j

def shows (p : Space) (z : Point) :=
  ∃ j < q.count, ∃ v, q.print j p v ∧ z = (q.spot j,0) + v

def front (b : Box) (i : Bool) : Boundary where
  normal := bearing (some i)
  level := b.x/2
  pair p y := ∃ z, q.shows p z ∧ y = dock b (some i) z

structure Room (D w : ℝ) : Prop where
  small : w/4 ≤ q.width
  large : q.width ≤ w
  fits : 100*w*q.count ≤ D/8

lemma close (h : q.Room D w) (pos : 0 < w) {j} (lt : j < q.count) : |q.spot j| ≤ D/8 := by
  have a : 0 < q.width := by linarith [h.small]
  rw [spot,abs_of_nonneg (by positivity)]
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h.large (by norm_num))
    (Nat.cast_le.mpr lt.le) (by positivity) (by positivity)) h.fits

lemma pitch {d : ℝ} (h : w/4 ≤ d) (pos : 0 < w) {i j : ℕ} (ne : i ≠ j) :
    20*w ≤ |100*d*i - 100*d*j| := by
  wlog l : i < j generalizing i j
  · rw [abs_sub_comm]; exact this ne.symm (lt_of_le_of_ne (not_lt.mp l) ne.symm)
  have a : 0 < d := by linarith
  have b : (i:ℝ)+1 ≤ j := by exact_mod_cast l
  refine le_trans ?_ (neg_le_abs _)
  linarith [mul_le_mul_of_nonneg_left b a.le]

end Lineup

structure Ranking (side : I → Gate) (count : Gate → ℕ) (j : I → ℕ) : Prop where
  bound : ∀ i, j i < count (side i)
  unique : ∀ i k, side i = side k → j i = j k → i = k
  full : ∀ g k, k < count g → ∃ i, side i = g ∧ j i = k

def orientAt (a d : Roll) : Gate → Roll
  | some _ => a
  | none => d

def viewed (a d : Roll) : Gate → Point → Point
  | some i => a.intoChild i
  | none => d.flat

theorem viewed_add (a d g x y) : viewed a d g (x+y) = viewed a d g x + viewed a d g y := by
  cases g
  · exact d.flat_add _ _
  exact a.intoChild_add _ _ _

theorem viewed_site (a d g t) : viewed a d g ((orientAt a d g).rev.flat (t,0)) = (t,0) := by
  rcases g with _|i
  · exact d.flat_rev _
  simp [viewed,orientAt,Roll.intoChild,Roll.flat_rev,mirrorY,signed]

lemma signed_sub (i : Bool) (x y : ℝ) : signed i (x-y) = signed i x - signed i y := by
  cases i <;> simp [signed]; ring

namespace Roll

def aux (r : Roll) (t : ℝ) := if r.switch then signed (!r.up) t else t

lemma aux_le (r : Roll) (t) : |r.aux t| = |t| := by unfold aux; split <;> simp [abs_signed]

lemma aux_gap (r : Roll) (s t) : |r.aux s-r.aux t| = |s-t| := by
  unfold aux; split
  · rw [← signed_sub,abs_signed]
  rfl

lemma aux_last (r : Roll) (p : I → ℝ) (hp : Pitch w p) :
    Pitch w (fun i => (r.flat (p i,0)).1) ∨ ∀ i, (r.flat (p i,0)).2 = r.aux (p i) := by
  rcases r with ⟨s,f⟩
  cases s
  · left; intro i j ne
    change 20*w ≤ |signed f (p i) - signed f (p j)|
    rw [← signed_sub,abs_signed]; exact hp i j ne
  exact .inr (fun _ => rfl)

end Roll

variable [Finite I]

theorem Stocked.turn_rows (h : Stocked S) (high : 1000*D ≤ G)
    (y : I → ℝ) (bound : ∀ i, |y i| ≤ D/8) (sep : Orderly (fun i => (S.port i).g) w y)
    (a d : Roll) : ∃ A : Stand.Schedule S,
      (∀ g, (A.bank g).span = bankLength D w G g) ∧ (A.bank none).narrow ∧
      ∀ i, viewed a d (S.port i).g (A.target i) = (y i,0) := by
  let r (g) := (orientAt a d g).rev
  let F (i : I) := r (S.port i).g
  have small (i : I) : |((F i).flat (y i,0)).1| ≤ D/8 ∧ |((F i).flat (y i,0)).2| ≤ D/8 := by
    have ht : ‖(F i).flat (y i,0)‖ ≤ D/8 := by
      rw [Roll.flat_norm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_zero,
        max_eq_left (abs_nonneg _)]; exact bound i
    exact max_le_iff.mp ht
  refine ⟨⟨fun i => (F i).flat (y i,0),fun i => (F i).aux (y i),bankLength D w G,
    (by intro g; cases g <;> simp only [bankLength] <;> linarith [h.wide,h.large]),
    h.large,h.wide,?_⟩,fun _ => rfl,fun i => (small _).1,fun i => viewed_site ..⟩
  intro g
  have k : 1 ≤ D := by linarith [h.wide,h.large]
  have l : D/8 ≤ if g = none then D/8 else 5*D := by split <;> linarith
  have e (i : S.Group g) : F i = r g := congrArg r i.property
  refine ⟨k,le_rfl,by split <;> linarith,?_,?_,?_,h.steps.pitch g,?_,?_⟩
  · exact fun i => ⟨h.first i,by simpa only [i.property] using h.second i⟩
  · exact fun i => ⟨(small i).1.trans (by linarith),(small i).2.trans l⟩
  · intro i; rw [Roll.aux_le]; exact (bound i).trans l
  · intro i j ne
    dsimp only
    rw [e i,e j,Roll.aux_gap]
    exact sep.pitch g i j ne
  simp only [e]
  exact (r g).aux_last _ (sep.pitch g)

variable {Q : Gate → Lineup} {j : I → ℕ}

theorem Stocked.rows (h : Stocked S) (high : 1000*D ≤ G) (a d : Roll)
    (room : ∀ g, (Q g).Room D w)
    (rank : Ranking (fun i => (S.port i).g) (fun g => (Q g).count) j) :
    ∃ A : Stand.Schedule S, (∀ g, (A.bank g).span = bankLength D w G g) ∧
      (A.bank none).narrow ∧
      ∀ i, viewed a d (S.port i).g (A.target i) = ((Q (S.port i).g).spot (j i),0) := by
  have pos : 0 < w := by linarith [h.large]
  refine h.turn_rows high _ (fun i => (Q _).close (room _) pos (rank.bound i)) ?_ a d
  intro i k eq ne
  dsimp only at eq ⊢
  rw [eq]; exact Lineup.pitch (room _).small pos (fun e => ne (rank.unique _ _ eq e))

#print axioms Stocked.turn_rows
#print axioms Stocked.rows

end Diao
end
