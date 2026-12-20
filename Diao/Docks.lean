module

public import Diao.Crowns

/-!
The two large end converters and all the small outgoing converters at
their actual positions. A raised socket is indexed by a split interval,
not by a nonempty list. Bounds apply on the entire enclosing prisms.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

variable {R k : ℕ} {D : ℝ}

abbrev Ledger.Socket (P : Ledger R k) := Bool ⊕ {j // P.split j = true}

def Ledger.count (P : Ledger R k) : P.Socket → ℕ :=
  Sum.elim (fun b => ∑ j, P.sizes b j) (fun j => P.right j + P.left j)

lemma coord_close {x y : Space} (near : dist x y < 1) (i : Fin 3) : |x i-y i| < 1 := by
  rw [← Real.dist_eq]; exact (PiLp.dist_apply_le _ _ _).trans_lt near

namespace Rack

variable (B : Rack R k D) (P : Ledger R k)

def mouth : (a : P.Socket) → Window (P.count a)
  | .inl b => B.portAt P b
  | .inr j => B.crown P j

def frame : P.Socket → Motion
  | .inl b => (alongX.trans (AffineIsometryEquiv.constVAdd ℝ Space !₂[D,0,-D])).trans
      (if b then AffineIsometryEquiv.refl _ _ else reflectX)
  | .inr j => AffineIsometryEquiv.constVAdd ℝ Space !₂[0,B.site j,100*L R]

def seat : P.Socket → Set Space
  | .inl b => {x | x 0 = signed b D}
  | .inr j => roofPlane R ∩ B.topZone j

lemma side_frame (b : Bool) (q : ℝ × ℝ) (t : ℝ) :
    B.frame P (.inl b) (atLevel q t) = inlet D (signed b (D+t)) q := by
  cases b <;> ext i <;> fin_cases i
  all_goals first | rfl | exact zero_add _ | exact neg_add_eq_sub _ _

lemma top_frame (j : {j // P.split j = true}) (q : ℝ × ℝ) (t : ℝ) :
    B.frame P (.inr j) (atLevel q t) = outlet (B.site j) (100*L R+t) q := by
  ext i; fin_cases i; exacts [zero_add _,rfl,rfl]

theorem seat_eq (a : P.Socket) (u : Depth) :
    (fun q => B.frame P a (atLevel q 0)) '' (B.mouth P a).face.sectionAt u =
      B.relief P u ∩ B.seat P a := by
  cases a with
  | inl b =>
    simp only [side_frame,add_zero]
    have e : |signed b D| = D := by rw [abs_signed,abs_of_pos B.endFace.pos]
    exact (B.end_section P u (by rw [e]; linarith [B.size,B.room]) e.le).symm
  | inr j =>
    simp only [top_frame,add_zero]
    exact (B.top_section P u j j.property).symm

def reach (a : P.Socket) := {x | ∃ (q : ℝ × ℝ) (t : ℝ), ‖q‖ ≤ 2*(B.mouth P a).S ∧
  t ∈ Icc 0 (10*(B.mouth P a).S) ∧ x = B.frame P a (atLevel q t)}

lemma reach_side {b : Bool} {x : Space} (h : x ∈ B.reach P (.inl b)) :
    ∃ t ∈ Icc 0 (10*D), x 0 = signed b (D+t) ∧ |x 1| ≤ 2*D ∧ |x 2+D| ≤ 2*D := by
  obtain ⟨q,t,w,v,rfl⟩ := h
  rw [B.side_frame]
  exact ⟨t,v,rfl,(le_max_left _ _).trans w,by
    change |q.2-D+D| ≤ 2*D; rw [sub_add_cancel]; exact (le_max_right _ _).trans w⟩

lemma reach_top {j : {j // P.split j = true}} {x : Space} (h : x ∈ B.reach P (.inr j)) :
    x 2 ∈ Icc (100*L R) (110*L R) ∧ |x 0| ≤ 2*L R ∧ |x 1-B.site j| ≤ 2*L R := by
  obtain ⟨q,t,w,⟨l,r⟩,rfl⟩ := h
  change t ≤ 10*L R at r
  rw [B.top_frame]
  refine ⟨?_,(le_max_left _ _).trans w,?_⟩
  · change 100*L R+t ∈ _
    constructor <;> linarith
  change |B.site j+q.2-B.site j| ≤ 2*L R
  rw [add_sub_cancel_left]; exact (le_max_right _ _).trans w

lemma opposite {b : Bool} {j : {j // P.split j = true}} {x y : Space}
    (side : x ∈ B.reach P (.inl b)) (top : y ∈ B.reach P (.inr j)) : 1 ≤ dist x y := by
  obtain ⟨t,⟨lo,_⟩,e,_⟩ := B.reach_side P side
  have a := abs_sub_abs_le_abs_sub (x 0) (y 0)
  rw [← Real.dist_eq] at a
  have h := a.trans (PiLp.dist_apply_le x y 0)
  rw [e,abs_signed,abs_of_nonneg (by linarith [B.endFace.pos] : 0 ≤ D+t)] at h
  linarith only [h,lo,(B.reach_top P top).2.1,B.room,B.scale.1]

theorem reach_gap (a b : P.Socket) (ne : a ≠ b) :
    ∀ x ∈ B.reach P a, ∀ y ∈ B.reach P b, 1 ≤ dist x y := by
  intro x hx y hy
  rcases a with a|a <;> rcases b with b|b
  · obtain ⟨s,⟨l,_⟩,e,_⟩ := B.reach_side P hx
    obtain ⟨t,⟨r,_⟩,f,_⟩ := B.reach_side P hy
    apply le_trans _ (PiLp.dist_apply_le x y 0)
    rw [e,f,Real.dist_eq]
    cases a <;> cases b <;> simp [signed] at ne ⊢
    all_goals rw [le_abs]; first | left; linarith [B.room,B.scale.1] | right; linarith [B.room,B.scale.1]
  · exact B.opposite P hx hy
  · rw [dist_comm]; exact B.opposite P hy hx
  have h := (B.reach_top P hx).2.2
  have m := (B.reach_top P hy).2.2
  have g := B.far (show a.val ≠ b.val from fun e => ne (congrArg _ (Subtype.ext e)))
  rw [← Real.dist_eq] at h m g
  linarith only [dist_triangle4 (B.site a) (x 1) (y 1) (B.site b),dist_comm (x 1) (B.site a),
    h,m,g,B.scale.1,PiLp.dist_apply_le x y 1]

theorem contact_only (a : P.Socket) (q : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) (u : Depth)
    (h : B.frame P a (atLevel q t) ∈ B.relief P u) : t = 0 := by
  obtain ⟨x,_,_,z⟩ := B.box P (B.thin u) h
  cases a with
  | inl b =>
    rw [B.side_frame] at x
    change |signed b (D+t)| ≤ D at x
    rw [abs_signed] at x
    linarith [le_abs_self (D+t)]
  | inr j =>
    rw [B.top_frame] at z
    change 100*L R+t ≤ 100*L R at z
    linarith

#print axioms seat_eq
#print axioms reach_gap
#print axioms contact_only

end Rack
end Diao
end
