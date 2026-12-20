module

public import Diao.Faces

/-!
Rebase a folded face at any gap, even between two teeth in the same
row. The second part of the list makes an extra lap in the lifted
perimeter; it has the same physical coordinates as before.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

variable {n R : ℕ} {S : ℝ} {b c : Bead} {d t u : ℝ}

def Bead.advance (b : Bead) (t : ℝ) : Bead := {b with a := b.a+t}

lemma Bead.Follows.advance (h : b.Follows c d) {e : ℝ} (eq : d+t = u+e) :
    (b.advance t).Follows (c.advance u) e := by
  simp only [Bead.Follows,Bead.advance]
  rcases h with f|⟨f,p⟩
  · left; linarith
  exact .inr ⟨by linarith,p⟩

structure Window (n : ℕ) where
  R : ℕ
  S : ℝ
  face : Face R S
  seat : Fin n → Seat
  fits : face.Fits seat
  start : Fin (n+1)

namespace Window

def index (k : Fin (n+1)) (i : Fin n) : Fin n :=
  if h : i.val + k.val < n then ⟨_,h⟩ else ⟨i.val + k.val - n,by omega⟩

theorem bijective (k : Fin (n+1)) : Bijective (index k) := by
  suffices h : Injective (index k) from ⟨h,Finite.surjective_of_injective h⟩
  intro i j e
  have := congrArg Fin.val e
  unfold index at this
  split_ifs at this <;> dsimp only at this <;> omega

variable (W : Window n)

def lap (i : Fin n) := if i.val + W.start.val < n then (0:ℝ) else 8*W.S

def beads (i : Fin n) := (Seat.bead W.R (W.seat (index W.start i))).advance (W.lap i)

def marks := Rows.read W.beads 1

theorem rows : Rows W.S W.beads := by
  have row := W.face.rows W.fits
  constructor
  · intro i
    obtain ⟨a,_,p⟩ := row.valid (index W.start i)
    have r : (1:ℝ) ≤ W.R := by exact_mod_cast W.face.positive
    have hi := (W.face.space (W.fits.valid (index W.start i))).2
    have hs := W.face.pos
    simp only [comp_apply] at a p
    refine ⟨?_,?_,p⟩ <;> simp only [beads,Bead.advance,lap] <;> split <;> linarith
  intro i j lt
  have ord (k : Fin n) : (index W.start k).val =
      if k.val + W.start.val < n then k.val + W.start.val else k.val + W.start.val - n := by
    unfold index; split <;> rfl
  by_cases h : (i.val + W.start.val < n) ↔ (j.val + W.start.val < n)
  · have le : index W.start i < index W.start j := by
      rw [Fin.lt_def,ord,ord]; split_ifs <;> omega
    have same : W.lap i = W.lap j := by unfold lap; simp only [h]
    obtain ⟨l,k⟩ := row.follows _ _ le
    exact ⟨l.advance (by rw [same,zero_add,add_zero]),k.advance (by rw [same,add_comm])⟩
  have l : i.val + W.start.val < n := by omega
  have k : ¬ j.val + W.start.val < n := by omega
  have le : index W.start j < index W.start i := by
    rw [Fin.lt_def,ord,ord,ite_eq_left l,ite_eq_right k]; omega
  obtain ⟨a,b⟩ := row.follows _ _ le
  exact ⟨b.advance (by simp [lap,l,k]),a.advance (by simp [lap,l,k])⟩

lemma coords (i : Fin n) : W.marks i =
    let p := W.seat (index W.start i)
    (p.site + p.offset W.R + W.lap i,Slot.z W.R p.i) := by
  let p := W.seat (index W.start i)
  have e := Seat.read (W.face.valid (W.fits.valid (index W.start i)))
  change ((Seat.bead W.R p).advance (W.lap i)).atTime 1 = _
  rw [show ((Seat.bead W.R p).advance (W.lap i)).atTime 1 =
    (((Seat.bead W.R p).atTime 1).1 + W.lap i,((Seat.bead W.R p).atTime 1).2) by
      simp only [Bead.atTime,Bead.step,Bead.slide,Bead.advance]
      congr 1; rw [add_right_comm,add_sub_right_comm]; rfl]
  dsimp only [p]; rw [e]

theorem same_position (i : Fin n) : Square.marks W.S W.marks i =
    let p := W.seat (index W.start i)
    Square.place W.S (p.site + p.offset W.R) (Slot.z W.R p.i) := by
  unfold Square.marks
  rw [W.coords]
  dsimp only
  unfold lap
  split
  · rw [add_zero]
  simpa only [Int.cast_one,one_mul] using Square.period W.face.pos
    ((W.seat (index W.start i)).site + (W.seat (index W.start i)).offset W.R)
    (Slot.z W.R (W.seat (index W.start i)).i) 1

def Exact (f : Belt.Profile W.S W.marks) : Prop :=
  ∀ x y, y ∈ Ico 0 (8*W.S) → ∀ k : ℤ, Belt.abscissa W.S W.marks x = y + k*(8*W.S) →
    f.value x = W.face.relief y

theorem profile : ∃ f : Belt.Profile W.S W.marks, W.Exact f := by
  obtain ⟨g,cont,per,bound,eq⟩ := W.face.periodic_graph
  have label (i) : g (W.marks i).1 = (W.marks i).2 := by
    obtain ⟨a,h⟩ := W.face.marked (W.fits.valid (index W.start i))
    have m := (eq a).trans h
    rw [Seat.read (W.face.valid (W.fits.valid _))] at m
    rw [W.coords]
    dsimp only [lap]; split
    · rw [add_zero]; exact m
    rw [per _]; exact m
  obtain ⟨f,hf⟩ := Belt.Profile.of_graph cont bound per label
  refine ⟨f,fun x y hy k h => ?_⟩
  rw [hf,h,← zsmul_eq_mul,(per.zsmul k) _,eq hy]

theorem connect (V : Window n) (l : W.S ≤ S) (r : V.S ≤ S) :
    ∃ f g F, W.Exact f ∧ V.Exact g ∧ Belt.Converts S f g F ∧ Pipes (F '' Belt.tracks n) := by
  obtain ⟨f,hf⟩ := W.profile
  obtain ⟨g,hg⟩ := V.profile
  obtain ⟨F,h⟩ := Belt.convert W.face.pos V.face.pos l r W.rows V.rows f g
  exact ⟨f,g,F,hf,hg,h,h.pipes⟩

end Window

#print axioms Window.bijective
#print axioms Window.same_position
#print axioms Window.connect

end Diao
end
