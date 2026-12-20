module

public import Diao.Rack
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
Make the folds in the central join by a homeomorphism of ambient space.
At a given y, raise the roof by u and widen the two walls by u. Modify
the x and z coordinates separately. The map fixes the levels of the
end faces, the floor, and the tops of all towers. No derivative estimate
in the y direction is needed.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao

variable {a t u : ℝ}

namespace Warp

def pad (a t : ℝ) := min 1 (max 0 (2 - 4*|t|/a))

def across (a u x : ℝ) := x + u*(pad a (x-a) - pad a (x+a))
def up (a u z : ℝ) := z + u*pad a z

lemma full (ha : 0 < a) (h : |t| ≤ a/4) : pad a t = 1 := by
  apply min_eq_left
  apply le_trans _ (le_max_right _ _)
  linarith [(div_le_one ha).mpr (show 4*|t| ≤ a by linarith)]

lemma empty (ha : 0 < a) (h : a/2 ≤ |t|) : pad a t = 0 := by
  have le : 2 ≤ 4*|t|/a := (le_div_iff₀ ha).mpr (by linarith)
  rw [pad,max_eq_left (sub_nonpos.mpr le),min_eq_right zero_le_one]

lemma fixedX (ha : 0 < a) (h : 2*a ≤ |t|) (u : ℝ) : across a u t = t := by
  rw [across,empty ha (show a/2 ≤ |t-a| by linarith [abs_sub_abs_le_abs_sub t a,abs_of_pos ha]),
    empty ha (show a/2 ≤ |t+a| by
      rw [← sub_neg_eq_add]; linarith [abs_sub_abs_le_abs_sub t (-a),abs_neg a,abs_of_pos ha])]
  ring

lemma fixedZ (ha : 0 < a) (h : a/2 ≤ |t|) (u : ℝ) : up a u t = t := by
  rw [up,empty ha h,mul_zero,add_zero]

lemma right (ha : 0 < a) (h : |t-a| ≤ a/4) (u : ℝ) : across a u t = t+u := by
  rw [across,full ha h,empty ha (show a/2 ≤ |t+a| by linarith [(abs_le.mp h).1,le_abs_self (t+a)])]
  ring

lemma left (ha : 0 < a) (h : |t+a| ≤ a/4) (u : ℝ) : across a u t = t-u := by
  rw [across,empty ha (show a/2 ≤ |t-a| by linarith [(abs_le.mp h).2,neg_le_abs (t-a)]),full ha h]
  ring

lemma top (ha : 0 < a) (h : |t| ≤ a/4) (u : ℝ) : up a u t = t+u := by
  rw [up,full ha h,mul_one]

@[fun_prop] lemma continuous_pad (a : ℝ) : Continuous (pad a) := by unfold pad; fun_prop

@[fun_prop] lemma continuous_across (a u : ℝ) : Continuous (across a u) := by unfold across; fun_prop

@[fun_prop] lemma continuous_up (a u : ℝ) : Continuous (up a u) := by unfold up; fun_prop

private lemma speed (ha : 0 < a) (x y : ℝ) : a*|pad a x - pad a y| ≤ 4*|x-y| := by
  rw [mul_comm,← le_div_iff₀ ha]
  unfold pad
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity)
    ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)))
  rw [sub_sub_sub_cancel_left,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos ha,
    abs_of_pos (by norm_num : (0:ℝ) < 4),abs_sub_comm |y|]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le x y)
    (by norm_num)) ha.le

private lemma mono {f : ℝ → ℝ} (ha : 0 < a) (hu : 0 ≤ u) (small : 8*u < a)
    (lip : ∀ x y, a*|f x-f y| ≤ 8*|x-y|) : StrictMono (fun x => x+u*f x) := by
  intro x y lt
  have b := lip x y
  rw [abs_of_neg (sub_neg.mpr lt)] at b
  have c := mul_le_mul_of_nonneg_left (le_abs_self (f x-f y)) ha.le
  have p := mul_le_mul_of_nonneg_left (c.trans b) hu
  apply lt_of_mul_lt_mul_left _ ha.le
  dsimp only
  linarith only [p,mul_lt_mul_of_pos_right small (sub_pos.mpr lt)]

lemma incX (ha : 0 < a) (hu : 0 ≤ u) (small : 8*u < a) : StrictMono (across a u) := by
  apply mono ha hu small (f := fun x => pad a (x-a) - pad a (x+a))
  intro x y
  rw [sub_sub_sub_comm]
  have p := speed ha (x-a) (y-a)
  have q := speed ha (x+a) (y+a)
  rw [sub_sub_sub_cancel_right] at p
  rw [add_sub_add_right_eq_sub] at q
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _) ha.le).trans (by linarith)

lemma incZ (ha : 0 < a) (hu : 0 ≤ u) (small : 8*u < a) : StrictMono (up a u) := by
  exact mono ha hu small (f := pad a) fun x y => by linarith [speed ha x y,abs_nonneg (x-y)]

lemma onto {f : ℝ → ℝ} (a : ℝ) (hf : Continuous f) (fix : ∀ t, 2*a ≤ |t| → f t = t) :
    Surjective f := by
  intro y
  let x := min y (-2*a)
  let z := max y (2*a)
  have l : x ≤ y := min_le_left _ _
  have r : y ≤ z := le_max_left _ _
  have mem : y ∈ Icc (f x) (f z) := by
    rw [fix x (by linarith [show x ≤ -2*a from min_le_right _ _,neg_le_abs x]),
      fix z ((le_max_right _ _).trans (le_abs_self _))]
    exact ⟨l,r⟩
  obtain ⟨t,_,eq⟩ := intermediate_value_Icc (l.trans r) hf.continuousOn mem
  exact ⟨t,eq⟩

end Warp

namespace Rack

open Warp

variable {R k : ℕ} {D : ℝ} (B : Rack R k D)

def warp (p : Space) : Space :=
  !₂[across (L R) (B.roof (p 1)) (p 0),p 1,Warp.up (L R) (B.roof (p 1)) (p 2)]

include B in
lemma size : 0 < L R := by linarith [B.scale.1]

lemma small (y : ℝ) : 0 ≤ B.roof y ∧ 8*B.roof y < L R := by
  obtain ⟨l,h⟩ := (B.bank 0).bound B.positive y
  exact ⟨l,by unfold roof L; linarith [(Nat.cast_pos (α := ℝ)).mpr B.positive]⟩

lemma monotoneX (y : ℝ) : StrictMono (across (L R) (B.roof y)) :=
  incX B.size (B.small y).1 (B.small y).2

lemma monotoneZ (y : ℝ) : StrictMono (Warp.up (L R) (B.roof y)) :=
  incZ B.size (B.small y).1 (B.small y).2

@[fun_prop] theorem continuous_warp : Continuous B.warp := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [roof,across,Warp.up] <;> fun_prop

theorem homeomorph : IsHomeomorph B.warp := by
  have inj : Injective B.warp := by
    intro p q eq
    have y : p 1 = q 1 := congrArg (· 1) eq
    have x : across (L R) (B.roof (p 1)) (p 0) = across (L R) (B.roof (q 1)) (q 0) := congrArg (· 0) eq
    have z : Warp.up (L R) (B.roof (p 1)) (p 2) = Warp.up (L R) (B.roof (q 1)) (q 2) := congrArg (· 2) eq
    rw [y] at x z
    ext i; fin_cases i
    exacts [(B.monotoneX _).injective x,y,(B.monotoneZ _).injective z]
  refine isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(B.continuous_warp.isOpenEmbedding_of_injective (E := Space) (F := Space) inj rfl).isEmbedding,?_⟩
  intro p
  obtain ⟨x,hx⟩ := onto (L R) (continuous_across _ (B.roof (p 1))) (fun _ h => fixedX B.size h _) (p 0)
  obtain ⟨z,hz⟩ := onto (L R) (continuous_up _ (B.roof (p 1))) (fun _ h =>
    fixedZ B.size (by linarith [B.size]) _) (p 2)
  refine ⟨!₂[x,p 1,z],?_⟩
  ext i; fin_cases i
  exacts [hx,rfl,hz]

end Rack

#print axioms Rack.homeomorph

end Diao
end
