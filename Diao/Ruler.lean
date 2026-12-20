module

public import Diao.Skin

/-!
Deform each axis independently. A ruler slides two sets of ticks by u
and -u, and fixes points far from all ticks. Its modulus of continuity
does not depend on the number of ticks.
-/

@[expose] public section

open Set Function Metric

noncomputable section
namespace Diao

structure Ruler (a : ℝ) where
  pos : 0 < a
  plus : Set ℝ
  minus : Set ℝ
  right : plus.Nonempty
  left : minus.Nonempty
  gap : ∀ x ∈ plus, ∀ y ∈ minus, a ≤ |x-y|

variable {a u x y : ℝ}

namespace Ruler

variable (r : Ruler a)

def slide (u x : ℝ) := x + (u/a)*(min (infDist x r.minus) a - min (infDist x r.plus) a)

@[fun_prop] theorem continuous : Continuous (uncurry r.slide) := by
  have c (S : Set ℝ) : Continuous (fun p : ℝ × ℝ => min (infDist p.2 S) a) :=
    ((lipschitz_infDist_pt S).continuous.comp continuous_snd).min continuous_const
  exact continuous_snd.add ((continuous_fst.div_const a).mul ((c _).sub (c _)))

lemma zero (x) : r.slide 0 x = x := by simp [slide]

lemma add (hx : x ∈ r.plus) (u) : r.slide u x = x+u := by
  have h : a ≤ infDist x r.minus := (le_infDist r.left).mpr fun y hy => by
    rw [Real.dist_eq]; exact r.gap x hx y hy
  rw [slide,infDist_zero_of_mem hx,min_eq_left r.pos.le,min_eq_right h,sub_zero,
    div_mul_cancel₀ _ r.pos.ne']

lemma sub (hx : x ∈ r.minus) (u) : r.slide u x = x-u := by
  have h : a ≤ infDist x r.plus := (le_infDist r.right).mpr fun y hy => by
    rw [dist_comm,Real.dist_eq]; exact r.gap y hy x hx
  rw [slide,infDist_zero_of_mem hx,min_eq_left r.pos.le,min_eq_right h,zero_sub,mul_neg,
    div_mul_cancel₀ _ r.pos.ne',sub_eq_add_neg]

lemma fixed (h : ∀ y ∈ r.plus, a ≤ |x-y|) (k : ∀ y ∈ r.minus, a ≤ |x-y|) (u) :
    r.slide u x = x := by
  rw [slide,min_eq_right ((le_infDist r.left).mpr (fun y hy => by rw [Real.dist_eq]; exact k y hy)),
    min_eq_right ((le_infDist r.right).mpr (fun y hy => by rw [Real.dist_eq]; exact h y hy)),
    sub_self,mul_zero,add_zero]

lemma strict (hu : |u| ≤ a/32) : StrictMono (r.slide u) := by
  intro x y lt
  have small : |u/a| ≤ 1/32 := by
    rw [abs_div,abs_of_pos r.pos]
    exact (div_le_iff₀ r.pos).mpr (by linarith)
  have lip (S : Set ℝ) : |min (infDist x S) a - min (infDist y S) a| ≤ y-x := by
    have l := (lipschitz_infDist_pt S).dist_le_mul x y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_of_neg (sub_neg.mpr lt),neg_sub] at l
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le l (by simp [lt.le]))
  let f (x) := min (infDist x r.minus) a - min (infDist x r.plus) a
  have h : |f x-f y| ≤ (y-x)+(y-x) := by
    unfold f
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (lip _) (lip _))
  have e := (abs_mul (u/a) (f x-f y)).trans_le
    (mul_le_mul small h (abs_nonneg _) (by norm_num))
  change x+(u/a)*f x < y+(u/a)*f y
  linarith only [lt,(le_abs_self _).trans e]

lemma onto (u : ℝ) : Surjective (r.slide u) := by
  have bound (x) : |r.slide u x - x| ≤ |u| := by
    have h (S : Set ℝ) : min (infDist x S) a ∈ Icc 0 a :=
      ⟨le_min infDist_nonneg r.pos.le,min_le_right _ _⟩
    rw [slide,add_sub_cancel_left,abs_mul,abs_div,abs_of_pos r.pos]
    apply le_trans _ (div_mul_cancel₀ |u| r.pos.ne').le
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (abs_nonneg _) r.pos.le)
    exact abs_le.mpr ⟨by linarith [(h r.minus).1,(h r.plus).2],
      by linarith [(h r.plus).1,(h r.minus).2]⟩
  have c : Continuous (r.slide u) := r.continuous.comp (continuous_const.prodMk continuous_id)
  intro y
  have range : y ∈ Icc (r.slide u (y-|u|)) (r.slide u (y+|u|)) :=
    ⟨by linarith [(abs_le.mp (bound (y-|u|))).2],by linarith [(abs_le.mp (bound (y+|u|))).1]⟩
  obtain ⟨x,_,h⟩ := intermediate_value_Icc (by linarith [abs_nonneg u] : y-|u| ≤ y+|u|)
    c.continuousOn range
  exact ⟨x,h⟩

end Ruler

namespace Rack

variable {R k : ℕ} {D : ℝ} (B : Rack R k D)

include B in
def xs : Ruler (L R) where
  pos := B.size
  plus := {L R}
  minus := {-L R}
  right := singleton_nonempty _
  left := singleton_nonempty _
  gap := by rintro _ rfl _ rfl; exact le_trans (by linarith [B.size]) (le_abs_self _)

def ys : Ruler (L R) where
  pos := B.size
  plus := insert D (range fun j => B.site j + L R)
  minus := insert (-D) (range fun j => B.site j - L R)
  right := ⟨D,mem_insert _ _⟩
  left := ⟨-D,mem_insert _ _⟩
  gap := by
    rintro _ (rfl|⟨i,rfl⟩) _ (rfl|⟨j,rfl⟩)
    · exact le_trans (by linarith [B.room,B.size]) (le_abs_self _)
    · exact le_trans (by linarith [B.room,B.size,(abs_le.mp (B.width j)).2]) (le_abs_self _)
    · exact le_trans (by linarith [B.room,B.size,(abs_le.mp (B.width i)).1]) (le_abs_self _)
    rcases lt_trichotomy i j with h|rfl|h
    · exact le_trans (by linarith [B.size,B.pitch _ _ h]) (neg_le_abs _)
    · exact le_trans (by linarith [B.size]) (le_abs_self _)
    exact le_trans (by linarith [B.size,B.pitch _ _ h]) (le_abs_self _)

include B in
def zs : Ruler (L R) where
  pos := B.size
  plus := {0}
  minus := {-2*D}
  right := singleton_nonempty _
  left := singleton_nonempty _
  gap := by rintro _ rfl _ rfl; exact le_trans (by linarith [B.size,B.room]) (le_abs_self _)

def expand (u : ℝ) (p : Space) : Space :=
  !₂[B.xs.slide u (p 0),B.ys.slide u (p 1),B.zs.slide u (p 2)]

@[fun_prop] theorem continuous_expand : Continuous (uncurry B.expand) := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact B.xs.continuous.comp (continuous_fst.prodMk ((PiLp.continuous_apply 2 _ _).comp continuous_snd))
  · exact B.ys.continuous.comp (continuous_fst.prodMk ((PiLp.continuous_apply 2 _ _).comp continuous_snd))
  exact B.zs.continuous.comp (continuous_fst.prodMk ((PiLp.continuous_apply 2 _ _).comp continuous_snd))

theorem expand_zero (p : Space) : B.expand 0 p = p := by
  ext i; fin_cases i
  exacts [B.xs.zero _,B.ys.zero _,B.zs.zero _]

theorem expand_bij (hu : |u| ≤ L R/32) : Bijective (B.expand u) := by
  constructor
  · intro p q h
    ext i; fin_cases i
    exacts [(B.xs.strict hu).injective (congrArg (· 0) h),(B.ys.strict hu).injective (congrArg (· 1) h),
      (B.zs.strict hu).injective (congrArg (· 2) h)]
  intro q
  obtain ⟨x,hx⟩ := B.xs.onto u (q 0)
  obtain ⟨y,hy⟩ := B.ys.onto u (q 1)
  obtain ⟨z,hz⟩ := B.zs.onto u (q 2)
  refine ⟨!₂[x,y,z],?_⟩
  ext i; fin_cases i
  exacts [hx,hy,hz]

end Rack

#print axioms Rack.continuous_expand
#print axioms Rack.expand_bij

end Diao
end
