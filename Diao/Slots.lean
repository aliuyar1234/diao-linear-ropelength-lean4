module

public import Diao.Converter
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
One slot for every list of length at most R². Keep the unused teeth,
including on an empty list: then the graph is independent of the list,
is even and can be used unchanged on both sides of a join. Its support
is well inside the central half of a side of half-length 1000R.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Slot

def H (R : ℕ) : ℝ := 4*(R+1:ℝ)
def base (R i : ℕ) : ℝ := 20 * ((i/R:ℕ):ℝ)
def z (R i : ℕ) : ℝ := 4*(((i%R:ℕ):ℝ)+1)
def x (R i : ℕ) := base R i + z R i / H R

def comb (R : ℕ) (s : ℝ) := H R * min (min ‖(s : AddCircle (20:ℝ))‖ 1) (max (100*R-|s|) 0)

variable {i j R : ℕ} {s : ℝ}

lemma height (hr : 0 < R) : 8 ≤ H R ∧ H R ≤ 8*R := by
  have : (1:ℝ) ≤ R := by exact_mod_cast hr
  unfold H; constructor <;> linarith

lemma tooth (hr : 0 < R) (i : ℕ) : 4 ≤ z R i ∧ z R i + 4 ≤ H R := by
  have le : ((i%R:ℕ):ℝ)+1 ≤ R := by exact_mod_cast Nat.mod_lt i hr
  unfold z H
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (i%R)]

lemma bounds (hr : 0 < R) (hi : i < R*R) :
    0 ≤ base R i ∧ base R i + 20 ≤ 20*R ∧ 0 ≤ x R i ∧ x R i < 20*R := by
  have v : ((i/R:ℕ):ℝ)+1 ≤ R := by exact_mod_cast (Nat.div_lt_iff_lt_mul hr).mpr hi
  have a : 0 ≤ base R i := by unfold base; positivity
  have b : base R i + 20 ≤ 20*R := by unfold base; linarith
  have k : 0 < H R := by unfold H; positivity
  have d := tooth hr i
  have f := (div_lt_one k).mpr (show z R i < H R by linarith [d.2])
  exact ⟨a,b,add_nonneg a (div_nonneg (by linarith [d.1]) k.le),by unfold x; linarith⟩

lemma ordered (lt : i < j) (R : ℕ) :
    base R i + 20 ≤ base R j ∨ base R i = base R j ∧ z R i + 4 ≤ z R j := by
  rcases (Nat.div_le_div_right (c := R) lt.le).eq_or_lt with e|h
  · have p := Nat.mod_add_div i R
    rw [e] at p
    have le : ((i%R:ℕ):ℝ)+1 ≤ ((j%R:ℕ):ℝ) := by
      exact_mod_cast (show i%R+1 ≤ j%R by have := Nat.mod_add_div j R; omega)
    exact .inr ⟨by rw [base,base,e],by unfold z; linarith⟩
  have le : ((i/R:ℕ):ℝ)+1 ≤ ((j/R:ℕ):ℝ) := by exact_mod_cast h
  left; unfold base; linarith

lemma separated (hr : 0 < R) (ne : i ≠ j) :
    4 ≤ dist (x R i,z R i) (x R j,z R j) := by
  wlog lt : i < j generalizing i j
  · rw [dist_comm]; exact this ne.symm (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)
  simp only [Prod.dist_eq,Real.dist_eq]
  rcases ordered lt R with h|⟨_,h⟩
  · have a : 0 < H R := by unfold H; positivity
    have p := (div_le_one a).mpr (show z R i ≤ H R by linarith [(tooth hr i).2])
    have q := div_nonneg (show 0 ≤ z R j by linarith [(tooth hr j).1]) a.le
    refine le_trans (le_trans ?_ (neg_le_abs _)) (le_max_left _ _)
    unfold x; linarith
  exact le_trans (le_trans (by linarith) (neg_le_abs _)) (le_max_right _ _)

@[fun_prop] theorem continuous_comb (R : ℕ) : Continuous (comb R) := by
  have c : Continuous (fun s : ℝ => (s : AddCircle (20:ℝ))) := AddCircle.continuous_mk' _
  exact continuous_const.mul ((c.norm.min continuous_const).min
    ((continuous_const.sub continuous_id.abs).max continuous_const))

theorem nonneg (R : ℕ) (s : ℝ) : 0 ≤ comb R s :=
  mul_nonneg (by unfold H; positivity) (le_min (le_min (norm_nonneg _) zero_le_one) (le_max_right _ _))

theorem range (hr : 0 < R) (s : ℝ) : comb R s ∈ Icc (0:ℝ) (8*R) :=
  ⟨nonneg _ _,(mul_le_of_le_one_right (by unfold H; positivity : 0 ≤ H R)
    ((min_le_left _ _).trans (min_le_right _ _))).trans (height hr).2⟩

theorem off (far : 100*R ≤ |s|) : comb R s = 0 := by
  simp only [comb,max_eq_right (sub_nonpos.mpr far),
    min_eq_right (le_min (norm_nonneg _) zero_le_one),mul_zero]

theorem even (R : ℕ) (s : ℝ) : comb R (-s) = comb R s := by
  rw [comb,comb,AddCircle.coe_neg,norm_neg,abs_neg]

theorem marked (hr : 0 < R) (hi : i < R*R) : comb R (x R i) = z R i := by
  have pos : 0 < H R := by unfold H; positivity
  have a : 0 ≤ z R i / H R := div_nonneg (by linarith [(tooth hr i).1]) pos.le
  have b := (div_le_one pos).mpr (show z R i ≤ H R by linarith [(tooth hr i).2])
  have p : ((base R i) : AddCircle (20:ℝ)) = 0 := by
    rw [show base R i = (i/R:ℕ) • (20:ℝ) by rw [nsmul_eq_mul,mul_comm]; rfl,
      AddCircle.coe_nsmul,AddCircle.coe_period,smul_zero]
  have k : ‖((x R i) : AddCircle (20:ℝ))‖ = z R i / H R := by
    rw [x,AddCircle.coe_add,p,zero_add,(AddCircle.norm_coe_eq_abs_iff 20 (by norm_num)).mpr,
      abs_of_nonneg a]
    rw [abs_of_nonneg a,abs_of_pos (by norm_num : (0:ℝ) < 20)]; linarith
  have c : 1 ≤ 100*R-|x R i| := by
    rw [abs_of_nonneg (bounds hr hi).2.2.1]
    have r : (1:ℝ) ≤ R := by exact_mod_cast hr
    linarith [(bounds hr hi).2.2.2]
  rw [comb,k,min_eq_left b,min_eq_left (b.trans (c.trans (le_max_left _ _))),mul_div_cancel₀ _ pos.ne']

#print axioms separated
#print axioms marked

end Diao.Slot
end
