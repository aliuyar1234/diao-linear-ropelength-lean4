module

public import Diao.Hub

/-!
Move whole windows between two rows in a prism. An auxiliary level belongs
to a *window*, not to one of its ends. The input row separates in the first
coordinate. The output can be transverse to it: in that case use its second
coordinates as the auxiliary levels and the last move is stationary.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

def Pace (f : ℝ → ℝ × ℝ) : Prop := ∀ s t, dist (f s) (f t) ≤ 64*|s-t|

lemma Pace.cont {f} (h : Pace f) : Continuous f := by
  refine LipschitzWith.continuous (K := 64) (LipschitzWith.of_dist_le_mul fun s t => ?_)
  simpa [Real.dist_eq] using h s t

variable {I : Type} {D L X Y : ℝ} {a b : I → ℝ × ℝ} {z : I → ℝ}

def Pitch (L : ℝ) (p : I → ℝ) := ∀ i j, i ≠ j → 20*L ≤ |p i - p j|

structure Throw (D L X Y : ℝ) (a b : I → ℝ × ℝ) (z : I → ℝ) : Prop where
  depth : 1 ≤ D
  span : X ≤ 5*D
  width : Y ≤ 5*D
  input : ∀ i, |(a i).1| ≤ X ∧ |(a i).2| ≤ Y
  output : ∀ i, |(b i).1| ≤ X ∧ |(b i).2| ≤ Y
  levels : ∀ i, |z i| ≤ Y
  start : Pitch L (fun i => (a i).1)
  middle : Pitch L z
  last : Pitch L (fun i => (b i).1) ∨ ∀ i, (b i).2 = z i

namespace Throw

def leg (D c x y t : ℝ) := x + (min (max (t-c) 0) D / D)*(y-x)

private lemma begin_leg {c x y t : ℝ} (h : t ≤ c) (hd : 0 < D) : leg D c x y t = x := by
  simp [leg,max_eq_right (sub_nonpos.mpr h),min_eq_left hd.le]

private lemma end_leg {c x y t : ℝ} (h : c+D ≤ t) (hd : 0 < D) : leg D c x y t = y := by
  rw [leg,min_eq_right ((show D ≤ t-c by linarith).trans (le_max_left _ _)),div_self hd.ne']
  ring

private lemma speed {x y : ℝ} (hx : |x| ≤ 5*D) (hy : |y| ≤ 5*D) (hd : 0 < D)
    (c s t : ℝ) : |leg D c x y s - leg D c x y t| ≤ 10*|s-t| := by
  let f (u : ℝ) := min (max (u-c) 0) D
  have gap : |f s-f t| ≤ |s-t| := by
    have lift (u v r : ℝ) (h : u-v ≤ r) (hr : 0 ≤ r) : f u-f v ≤ r := by
      simp only [f, min_def, max_def]; split_ifs <;> linarith
    have low := lift t s |s-t| (by linarith [neg_le_abs (s-t)]) (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith only [low],lift s t _ (le_abs_self _) (abs_nonneg _)⟩
  have e : leg D c x y s - leg D c x y t = (f s-f t)*((y-x)/D) := by
    unfold leg f; ring
  have bound : |(y-x)/D| ≤ 10 := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith only [abs_sub y x,hx,hy]
  rw [e,abs_mul,mul_comm (10:ℝ)]
  exact mul_le_mul gap bound (abs_nonneg _) (abs_nonneg _)

private lemma held {x y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ X) (hd : 0 < D) (c t : ℝ) :
    |leg D c x y t| ≤ X := by
  let u := min (max (t-c) 0) D / D
  have pos : 0 ≤ u := div_nonneg (le_min (le_max_right _ _) hd.le) hd.le
  have neg : 0 ≤ 1-u := sub_nonneg.mpr ((div_le_one hd).mpr (min_le_right _ _))
  rw [show leg D c x y t = (1-u)*x+u*y by unfold leg u; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg neg,abs_of_nonneg pos]
  linarith only [mul_le_mul_of_nonneg_left hx neg,mul_le_mul_of_nonneg_left hy pos]

def path (D : ℝ) (a b : I → ℝ × ℝ) (z : I → ℝ) (i : I) (t : ℝ) : ℝ × ℝ :=
  (leg D (2*D) (a i).1 (b i).1 t,
   leg D D (a i).2 (z i) t + leg D (3*D) (z i) (b i).2 t - z i)

variable (h : Throw D L X Y a b z)

include h

theorem pace (i) : Pace (path D a b z i) := by
  intro s t
  have p : 0 < D := zero_lt_one.trans_le h.depth
  have x := speed ((h.input i).1.trans h.span) ((h.output i).1.trans h.span) p (2*D) s t
  have y := speed ((h.input i).2.trans h.width) ((h.levels i).trans h.width) p D s t
  have w := speed ((h.levels i).trans h.width) ((h.output i).2.trans h.width) p (3*D) s t
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  dsimp only [path]
  apply max_le (by linarith only [x,abs_nonneg (s-t)])
  rw [sub_sub_sub_cancel_right,add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith [abs_nonneg (s-t)])

theorem early (i) {t} (ht : t ≤ D) : path D a b z i t = a i := by
  have hd := zero_lt_one.trans_le h.depth
  rw [path,begin_leg (by linarith : t ≤ 2*D) hd,begin_leg ht hd,
    begin_leg (by linarith : t ≤ 3*D) hd,add_sub_cancel_right]

theorem late (i) {t} (ht : 4*D ≤ t) : path D a b z i t = b i := by
  have hd := zero_lt_one.trans_le h.depth
  rw [path,end_leg (by linarith : 2*D+D ≤ t) hd,end_leg (by linarith : D+D ≤ t) hd,
    end_leg (by linarith : 3*D+D ≤ t) hd,add_sub_cancel_left]

theorem bounds (i t) : |(path D a b z i t).1| ≤ X ∧ |(path D a b z i t).2| ≤ Y := by
  have hd := zero_lt_one.trans_le h.depth
  refine ⟨held (h.input i).1 (h.output i).1 hd _ _,?_⟩
  dsimp only [path]
  rcases le_total t (3*D) with l|r
  · rw [begin_leg l hd,add_sub_cancel_right]
    exact held (h.input i).2 (h.levels i) hd _ _
  rw [end_leg (by linarith : D+D ≤ t) hd,add_sub_cancel_left]
  exact held (h.levels i) (h.output i).2 hd _ _

theorem separate (i j) (ne : i ≠ j) (t) : 20*L ≤ dist (path D a b z i t) (path D a b z j t) := by
  have hd := zero_lt_one.trans_le h.depth
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  dsimp only [path]
  rcases le_total t (2*D) with l|l
  · refine le_trans ?_ (le_max_left _ _)
    rw [begin_leg l hd,begin_leg l hd]; exact h.start i j ne
  rcases le_total t (3*D) with r|r
  · refine le_trans ?_ (le_max_right _ _)
    simp only [end_leg (by linarith : D+D ≤ t) hd,begin_leg r hd,add_sub_cancel_right]
    exact h.middle i j ne
  rcases h.last with e|e
  · refine le_trans ?_ (le_max_left _ _)
    rw [end_leg (by linarith : 2*D+D ≤ t) hd,end_leg (by linarith : 2*D+D ≤ t) hd]
    exact e i j ne
  refine le_trans ?_ (le_max_right _ _)
  simp only [end_leg (by linarith : D+D ≤ t) hd,add_sub_cancel_left,e]
  simp only [leg,sub_self,mul_zero,add_zero]
  exact h.middle i j ne

end Throw

#print axioms Throw.pace
#print axioms Throw.bounds
#print axioms Throw.separate

end Diao
end
