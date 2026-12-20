module

public import Diao.Spacing

/-!
Match all the potential rows of two racks, including those which are in
use on just one side. At the ends of each slot and on the blank return
side the coordinate change is ordinary multiplication by a constant.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Rack

variable {R S k : ℕ} {D d : ℝ} (B : Rack R k D) (C : Rack S k d)

def band (j : Fin k) := Ioo (B.site j - aperture R) (B.site j + aperture R)

lemma band_iff (j : Fin k) (y : ℝ) : y ∈ B.band j ↔ |y - B.site j| < aperture R := by
  simp only [band,mem_Ioo,abs_lt]; constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

lemma mark_band (j : Fin k) {i : ℕ} (hi : i < R*R) : B.atY j i ∈ B.band j := by
  obtain ⟨l,h⟩ := (Slot.bounds B.positive hi).2.2
  rw [band_iff,atY,add_sub_cancel_left,abs_of_nonneg l,aperture,L]
  linarith [Nat.cast_nonneg (α := ℝ) R]

lemma bands {j l : Fin k} (ne : j ≠ l) : Disjoint (B.band j) (B.band l) := by
  rw [disjoint_left]
  intro y m h
  rw [band_iff,aperture,abs_sub_comm] at m
  rw [band_iff,aperture] at h
  linarith [B.far ne,B.size,abs_sub_le (B.site j) y (B.site l)]

lemma outside (x : ℝ) (hx : D/4 ≤ |x|) (j) : x ∉ B.band j := by
  rw [band_iff,aperture]
  linarith [B.width j,B.room,B.size,abs_sub_abs_le_abs_sub x (B.site j)]

lemma fringe (j) (x : ℝ) (hx : |x - B.site j| = aperture R) (l) : x ∉ B.band l := by
  by_cases ne : j = l
  · rw [band_iff,← ne,hx]; exact lt_irrefl _
  rw [band_iff,aperture]
  rw [aperture,abs_sub_comm] at hx
  linarith [B.far ne,B.size,abs_sub_le (B.site j) x (B.site l)]

structure Respace where
  a : ℝ
  pos : 0 < a
  ratio : L S = a * L R
  wide : d = a * D
  aligned : ∀ j, C.site j = a * B.site j
  y : ℝ ≃o ℝ
  fixed : ∀ x, (∀ j, x ∉ B.band j) → y x = a*x
  tracks : ∀ j i, i < R*R → i < S*S → y (B.atY j i) = C.atY j i

theorem sync {a : ℝ} (ha : 0 < a) (ratio : L S = a * L R) (wide : d = a * D)
    (spots : ∀ j, C.site j = a * B.site j) : Nonempty (B.Respace C) := by
  let m := min (R*R) (S*S)
  have band_eq (j : Fin k) (x) : a*x ∈ C.band j ↔ x ∈ B.band j := by
    rw [band_iff,band_iff,spots,← mul_sub,abs_mul,abs_of_pos ha,aperture,aperture,ratio,
      mul_div_assoc,← mul_sub,mul_lt_mul_iff_right₀ ha]
  have apply (A : Finset (Fin k)) : ∃ e : ℝ ≃o ℝ,
      (∀ x, (∀ j ∈ A, x ∉ B.band j) → e x = a*x) ∧
      ∀ j ∈ A, ∀ i < m, e (B.atY j i) = C.atY j i := by
    induction A using Finset.induction_on with
    | empty => exact ⟨OrderIso.mulLeft₀ a ha,fun _ _ => rfl,by simp⟩
    | @insert j A hj ih =>
      obtain ⟨e,off,at_e⟩ := ih
      have pairs (i) (hi : i < m) : a*B.atY j i ∈ C.band j ∧ C.atY j i ∈ C.band j :=
        ⟨(band_eq j _).mpr (B.mark_band _ (lt_min_iff.mp hi).1), C.mark_band _ (lt_min_iff.mp hi).2⟩
      have inc (i l : ℕ) (lt : i < l) (_ : l < m) : a*B.atY j i < a*B.atY j l ∧
          C.atY j i < C.atY j l :=
        ⟨mul_lt_mul_of_pos_left (add_lt_add_right (Slot.increasing B.positive lt) _) ha,
          add_lt_add_right (Slot.increasing C.positive lt) _⟩
      obtain ⟨f,goal,fixed⟩ := spacing pairs inc
      refine ⟨e.trans f,?_,?_⟩
      · intro x hx
        have h := hx j (Finset.mem_insert_self ..)
        rw [OrderIso.trans_apply,off x (fun k hk => hx k (Finset.mem_insert_of_mem hk)),
          fixed _ (fun b => h ((band_eq j x).mp b))]
      intro k hk i hi
      rw [OrderIso.trans_apply]
      rcases Finset.mem_insert.mp hk with rfl|old
      · have miss (l) (hl : l ∈ A) : B.atY k i ∉ B.band l :=
          disjoint_left.mp (B.bands (ne_of_mem_of_not_mem hl hj).symm)
            (B.mark_band _ (lt_min_iff.mp hi).1)
        rw [off _ miss]; exact goal i hi
      rw [at_e k old i hi,fixed _ (disjoint_left.mp (C.bands (ne_of_mem_of_not_mem old hj))
        (C.mark_band _ (lt_min_iff.mp hi).2))]
  obtain ⟨e,off,at_e⟩ := apply Finset.univ
  exact ⟨a,ha,ratio,wide,spots,e,fun x h => off x (fun j _ => h j),
    fun j i l r => at_e j (Finset.mem_univ _) i (lt_min l r)⟩

#print axioms sync

end Diao.Rack
end
