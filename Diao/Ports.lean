module

public import Diao.Windows

/-!
Instantiate the ports in the construction. On the raised disk use
clockwise order: run down its right side, then up its left side. Either
list may be empty. The marked heights agree exactly with the roof seats.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

def L (R : ℕ) : ℝ := 1000*R

variable {R n m : ℕ} {S : ℝ}

theorem Node.population {a t : ℝ} {s : Counts} {b : Box} (node : Node s a t b) (hn : n ≤ s.ends) :
    0 < rows t ∧ n ≤ rows t * rows t := by
  have ht : 0 < t := zero_lt_one.trans_le node.1
  have pop : s.ends ≤ rows t ^ 2 := by exact_mod_cast node.2.2.1
  exact ⟨Nat.ceil_pos.mpr (by positivity),by rw [← sq]; exact hn.trans pop⟩

theorem Scale.slot {s t : ℝ} (h : Scale t s) :
    L (rows t)/4 ≤ L (rows s) ∧ L (rows s) ≤ L (rows t) := by
  have a : (rows t:ℝ) ≤ 4*rows s := by exact_mod_cast h.2.2.1
  have b : (rows s:ℝ) ≤ rows t := by exact_mod_cast h.2.2.2
  unfold L; constructor <;> linarith

namespace Window

def single (hr : 0 < R) (k : Fin 4) : Face R (L R) where
  sites := {L R + k.val*(2*L R)}
  spacing := by simp
  positive := hr
  room := le_rfl
  ends := by
    intro c hc
    rw [Finset.mem_singleton.mp hc]
    have h : (k.val:ℝ) ≤ 3 := by exact_mod_cast (show k.val ≤ 3 by omega)
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ (R:ℝ) by positivity)
    unfold L
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) R,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k.val) (Nat.cast_nonneg R)]

def strand (c : ℝ) (back : Bool) (i : Fin n) : Seat := ⟨c,back,if back then i.rev.val else i.val⟩

lemma strand_lt {i j : Fin n} (lt : i < j) (c : ℝ) (b : Bool) :
    (strand c b i).Before (strand c b j) := by
  cases b <;> simp [Seat.Before,strand,lt]
  omega

lemma strand_fits {W : Face R S} {c : ℝ} (hc : c ∈ W.sites) (hn : n ≤ R*R)
    (b : Bool) (i : Fin n) : W.Accepts (strand c b i) :=
  ⟨hc,by simp only [strand]; split; exact i.rev.isLt.trans_le hn; exact i.isLt.trans_le hn⟩

def standard (hr : 0 < R) (hn : n ≤ R*R) (k : Fin 4) (back : Bool)
    (start : Fin (n+1)) : Window n where
  R := R
  S := L R
  face := single hr k
  seat := strand (L R + k.val*(2*L R)) back
  fits := ⟨strand_fits (Finset.mem_singleton_self _) hn back,fun _ _ h => strand_lt h _ _⟩
  start := start

def opposite (hr : 0 < R) : Face R (L R) where
  sites := {3*L R,7*L R}
  spacing := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl) _ (rfl|rfl) ne <;> try contradiction
    · rw [abs_sub_comm]; apply le_trans _ (le_abs_self _); unfold L; linarith [Nat.cast_nonneg (α := ℝ) R]
    apply le_trans _ (le_abs_self _); unfold L; linarith [Nat.cast_nonneg (α := ℝ) R]
  positive := hr
  room := le_rfl
  ends := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl) <;> unfold L <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) R]

def twins (hr : 0 < R) (a : n ≤ R*R) (b : m ≤ R*R) : Window (n+m) where
  R := R
  S := L R
  face := opposite hr
  seat := Fin.append (strand (3*L R) true) (strand (7*L R) false)
  fits := by
    constructor
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact strand_fits (by simp [opposite]) a _ _
      rw [Fin.append_right]; exact strand_fits (by simp [opposite]) b _ _
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> intro lt <;>
      simp only [Fin.append_left,Fin.append_right]
    · apply strand_lt; exact lt
    · left; simp only [strand,L]; linarith [(Nat.cast_pos (α := ℝ)).mpr hr]
    · simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at lt; omega
    exact strand_lt ((Fin.natAdd_lt_natAdd_iff _).mp lt) _ _
  start := 0

lemma index_zero (i : Fin n) : index 0 i = i := by
  simp [index,i.isLt]

private lemma right {i : ℕ} (hr : 0 < R) (hi : i < R*R) :
    Square.place (L R) (3*L R + -Slot.x R i) (Slot.z R i) = (L R + Slot.z R i,Slot.x R i) := by
  have p : 0 < L R := by unfold L; positivity
  obtain ⟨x,y⟩ := (Slot.bounds hr hi).2.2
  have z := (Slot.tooth hr i).2.trans (Slot.height hr).2
  have w : L R - Slot.x R i ∈ Icc (L R/2) (3*L R/2) := by
    unfold L; constructor <;> linarith
  have u : |Slot.z R i| ≤ L R/8 := by unfold L; rw [abs_le]; constructor <;> linarith [(Slot.tooth hr i).1]
  rw [show 3*L R + -Slot.x R i = L R - Slot.x R i + (↑(1:ℤ):ℝ)*(2*L R) by push_cast; ring,
    Square.place_turn p,Square.straight p w u]
  simp [Square.turn]

private lemma left {i : ℕ} (hr : 0 < R) (hi : i < R*R) :
    Square.place (L R) (7*L R + Slot.x R i) (Slot.z R i) = (-(L R + Slot.z R i),Slot.x R i) := by
  have p : 0 < L R := by unfold L; positivity
  obtain ⟨x,y⟩ := (Slot.bounds hr hi).2.2
  have z := (Slot.tooth hr i).2.trans (Slot.height hr).2
  have w : L R + Slot.x R i ∈ Icc (L R/2) (3*L R/2) := by
    unfold L; constructor <;> linarith
  have u : |Slot.z R i| ≤ L R/8 := by unfold L; rw [abs_le]; constructor <;> linarith [(Slot.tooth hr i).1]
  rw [show 7*L R + Slot.x R i = L R + Slot.x R i + (↑(3:ℤ):ℝ)*(2*L R) by push_cast; ring,
    Square.place_turn p,Square.straight p w u]
  norm_num [Square.turn,pow_succ,IsometryEquiv.mul_apply]

theorem top (hr : 0 < R) (a : n ≤ R*R) (b : m ≤ R*R) :
    let W := twins hr a b
    (∀ i : Fin n, Square.marks W.S W.marks (i.rev.castAdd m) = (L R + Slot.z R i,Slot.x R i)) ∧
    (∀ i : Fin m, Square.marks W.S W.marks (i.natAdd n) = (-(L R + Slot.z R i),Slot.x R i)) := by
  dsimp only
  constructor <;> intro i <;> rw [same_position] <;>
    simp only [twins,index_zero,Fin.append_left,Fin.append_right,strand,Seat.offset,
      Fin.rev_rev,ite_true,Bool.false_eq_true,ite_false]
  · exact right hr (i.isLt.trans_le a)
  exact left hr (i.isLt.trans_le b)

end Window

#print axioms Node.population
#print axioms Scale.slot
#print axioms Window.standard
#print axioms Window.top

end Diao
end
