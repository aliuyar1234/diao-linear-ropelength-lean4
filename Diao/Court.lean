module

public import Diao.Knees

/-!
Three banks of outlets in the gap: the two planes |x| = 11D and the
*central portion* of z = 110L. The large converters can extend above
this last plane. They cannot enter its central portion, even diagonally.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao

abbrev Gate := Option Bool

def court (D w : ℝ) := {p : Space | |p 0| ≤ 11*D ∧ |p 1| ≤ 5*D ∧ |p 2| ≤ 3*D ∧
  (|p 0| < D → p 2 ≤ 110*w)}

namespace Gate

variable {D w : ℝ} {p q : ℝ × ℝ} {s t : ℝ} {g h : Gate} {A : Set Space}

def frame (D w : ℝ) : Gate → Motion
  | some b => (alongX.trans (shift (11*D))).trans
      (if b then AffineIsometryEquiv.refl _ _ else reflectX)
  | none => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ Space !₂[0,0,110*w])

def put (D w : ℝ) (g : Gate) (q : ℝ × ℝ) (t : ℝ) := frame D w g (atLevel q t)

lemma side (D w : ℝ) (b : Bool) (q t) :
    put D w (some b) q t = !₂[signed b (11*D+t),q.1,q.2] := by
  cases b <;> ext i <;> fin_cases i <;> first | rfl | exact zero_add _

lemma top (D w : ℝ) (q t) : put D w none q t = !₂[q.2,q.1,110*w+t] := by
  ext i; fin_cases i; exacts [zero_add _,zero_add _,rfl]

lemma same (e : put D w g p s = put D w g q t) : p = q ∧ s = t :=
  level_inj ((frame D w g).injective e)

def lane (D : ℝ) (g : Gate) (q : ℝ × ℝ) := g = none → |q.2| ≤ D/2

def lip (D w : ℝ) (g : Gate) (A : Set Space) := {q | lane D g q ∧ put D w g q 0 ∈ A}

def Collared (D w : ℝ) (A : Set Space) := ∀ g q t, lane D g q → -1 < t → t ≤ 0 →
  put D w g q t ∈ A → put D w g q 0 ∈ A

lemma Collared.union {B : Set Space} (a : Collared D w A) (b : Collared D w B) :
    Collared D w (A ∪ B) := fun g q t l x y h => h.imp (a g q t l x y) (b g q t l x y)

lemma Collared.family {I : Type} {B : I → Set Space} (a : ∀ i, Collared D w (B i)) :
    Collared D w (⋃ i, B i) := by
  intro g q t l x y h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨i,a i g q t l x y hi⟩

lemma facing (hd : 4 ≤ D) (l : lane (D/2) g q)
    (hx : put D w g p t ∈ court D w) (near : dist (put D w g p t) (put D w g q s) < 1) :
    lane D g p ∧ t ≤ 0 := by
  obtain ⟨bound,_,_,hi⟩ := hx
  cases g with
  | some b =>
    rw [side] at bound
    change |signed b (11*D+t)| ≤ _ at bound
    rw [abs_signed] at bound
    exact ⟨by simp [lane],by linarith [le_abs_self (11*D+t)]⟩
  | none =>
    have a : |p.2-q.2| < 1 := by
      rw [top,top] at near; exact coord_close near 0
    have b : |p.2| ≤ D/2 := by linarith only [a,l rfl,hd,abs_sub_abs_le_abs_sub p.2 q.2]
    rw [top] at hi
    have he : 110*w+t ≤ 110*w := hi (by change |p.2| < D; linarith)
    exact ⟨fun _ => b, by linarith⟩

lemma distinct (hd : 4 ≤ D) (ne : g ≠ h) (lp : lane D g p) (lq : lane D h q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : 1 ≤ dist (put D w g p s) (put D w h q t) := by
  refine le_trans ?_ (PiLp.dist_apply_le _ _ 0)
  rw [Real.dist_eq]
  cases g with
  | none =>
    cases h with
    | none => contradiction
    | some b =>
      rw [top,side,abs_sub_comm]
      refine le_trans ?_ (abs_sub_abs_le_abs_sub (signed b (11*D+t)) p.2)
      rw [abs_signed]; linarith [lp rfl,le_abs_self (11*D+t)]
  | some a =>
    cases h with
    | none =>
      rw [top,side]
      refine le_trans ?_ (abs_sub_abs_le_abs_sub (signed a (11*D+s)) q.2)
      rw [abs_signed]; linarith [lq rfl,le_abs_self (11*D+s)]
    | some b =>
      rw [side,side]
      change 1 ≤ |signed a (11*D+s)-signed b (11*D+t)|
      cases a <;> cases b <;> simp [signed] at ne ⊢
      all_goals rw [le_abs]; first | left; linarith | right; linarith

end Gate
end Diao
end
