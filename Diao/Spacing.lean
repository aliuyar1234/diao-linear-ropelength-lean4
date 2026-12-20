module

public import Diao.Letters

/-!
Change the spacings of two ordered lists within an interval by an
increasing homeomorphism supported in the interval. Only a finite number
of points need to be matched; no lower bound on their spacing is needed.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

private theorem shift_one {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    ∃ e : ℝ ≃o ℝ, e x = y ∧ ∀ z ∉ Ioo a b, e z = z := by
  wlog le : x ≤ y generalizing x y
  · obtain ⟨e,h,off⟩ := this hy hx (le_of_not_ge le)
    exact ⟨e.symm,e.symm_apply_eq.mpr h.symm,fun z hz => e.symm_apply_eq.mpr (off z hz).symm⟩
  let s := (y-a)/(x-a)
  let t := (b-y)/(b-x)
  have p : 1 ≤ s := (one_le_div (sub_pos.mpr hx.1)).mpr (sub_le_sub_right le _)
  have r : t ≤ 1 := (div_le_one (sub_pos.mpr hx.2)).mpr (sub_le_sub_left le _)
  have q : 0 < t := div_pos (sub_pos.mpr hy.2) (sub_pos.mpr hx.2)
  let f (z : ℝ) := max z (min (a+s*(z-a)) (b+t*(z-b)))
  have inc : StrictMono f := by
    intro u v h
    refine max_lt (h.trans_le (le_max_left _ _)) (lt_of_lt_of_le (lt_min ?_ ?_) (le_max_right _ _))
    · exact (min_le_left _ _).trans_lt (add_lt_add_right
        (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (zero_lt_one.trans_le p)) _)
    exact (min_le_right _ _).trans_lt (add_lt_add_right (mul_lt_mul_of_pos_left
      (sub_lt_sub_right h _) q) _)
  have off (z) (hz : z ∉ Ioo a b) : f z = z := by
    apply max_eq_left
    rw [mem_Ioo,not_and_or] at hz
    rcases hz with l|u
    · exact (min_le_left _ _).trans (by nlinarith [not_lt.mp l])
    exact (min_le_right _ _).trans (by nlinarith [not_lt.mp u])
  have onto : Surjective f := by
    intro z
    by_cases h : z ∈ Ioo a b
    · have c : Continuous f := by unfold f; fun_prop
      obtain ⟨u,_,e⟩ := intermediate_value_Icc (h.1.trans h.2).le c.continuousOn
        (show z ∈ Icc (f a) (f b) by rw [off a (by simp),off b (by simp)]; exact Ioo_subset_Icc_self h)
      exact ⟨u,e⟩
    exact ⟨z,off z h⟩
  refine ⟨inc.orderIsoOfSurjective f onto,?_,off⟩
  change f x = y
  unfold f s t
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx.1.ne'),← neg_sub b x,mul_neg,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hx.2.ne')]
  simp [max_eq_right le]

theorem spacing {a b : ℝ} {n : ℕ} {f g : ℕ → ℝ}
    (inside : ∀ i < n, f i ∈ Ioo a b ∧ g i ∈ Ioo a b)
    (order : ∀ i j, i < j → j < n → f i < f j ∧ g i < g j) :
    ∃ e : ℝ ≃o ℝ, (∀ i < n, e (f i) = g i) ∧ ∀ z ∉ Ioo a b, e z = z := by
  induction n with
  | zero => exact ⟨OrderIso.refl _,by simp,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨e,ok,off⟩ := ih (fun i h => inside i (Nat.lt_succ_of_lt h))
      (fun i j h k => order i j h (Nat.lt_succ_of_lt k))
    obtain ⟨x,y⟩ := inside n n.lt_succ_self
    have r : e (f n) < b := (e.strictMono x.2).trans_eq (off b (by simp))
    have l : ∃ c, a ≤ c ∧ c < e (f n) ∧ c < g n ∧ ∀ i < n, g i ≤ c := by
      cases n with
      | zero => exact ⟨a,le_rfl,(off a (by simp)).symm.trans_lt (e.strictMono x.1),y.1,by simp⟩
      | succ k =>
        have h := order k (k+1) (by omega) (by omega)
        refine ⟨g k,(inside k (by omega)).2.1.le,(ok k (by omega)).symm.trans_lt (e.strictMono h.1),
          h.2,fun i hi => ?_⟩
        rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
        · exact le_rfl
        exact (order i k lt (by omega)).2.le
    obtain ⟨c,ac,cx,cy,prev⟩ := l
    obtain ⟨d,h,stay⟩ := shift_one (show e (f n) ∈ Ioo c b from ⟨cx,r⟩) ⟨cy,y.2⟩
    refine ⟨e.trans d,?_,fun z hz => ?_⟩
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
      · exact h
      rw [OrderIso.trans_apply,ok i lt,stay _ (fun m => (prev i lt).not_gt m.1)]
    rw [OrderIso.trans_apply,off z hz,stay z (fun m => hz ⟨ac.trans_lt m.1,m.2⟩)]

lemma Slot.increasing {R : ℕ} (hr : 0 < R) : StrictMono (x R) := by
  intro i j lt
  have p := zero_lt_one.trans_le ((by norm_num : (1:ℝ) ≤ 8).trans (height hr).1)
  rcases ordered lt R with e|⟨e,w⟩
  · have a := (div_le_one p).mpr (show z R i ≤ H R by linarith [(tooth hr i).2])
    have b := div_nonneg (show 0 ≤ z R j by linarith [(tooth hr j).1]) p.le
    unfold x; linarith
  rw [x,x,e]; exact add_lt_add_right (div_lt_div_of_pos_right (by linarith) p) _

#print axioms spacing
#print axioms Slot.increasing

end Diao
end
