module

public import Diao.Tuck

/-!
The flattened surface determines the original height, even on the edge
of a square. Describe the marks on it by horizontal lines only.
-/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao.Rack

variable {R k : ℕ} {D : ℝ} {p q : Space} (B : Rack R k D) (P : Ledger R k)

private lemma recoverZ (hp : p ∈ B.skin P 0) (hq : q ∈ B.skin P 0) (e : B.tuck p = B.tuck q) :
    p 2 ≤ q 2 := by
  by_contra! lt
  have height : min (p 2) 0 = min (q 2) 0 := congrArg (· 2) e
  have pos : 0 < p 2 := lt_of_not_ge fun h => by
    rw [min_eq_left h,min_eq_left (lt.le.trans h)] at height; exact lt.ne height.symm
  obtain ⟨z,i,hi,_,less⟩ := B.tuck_hit P (hp.resolve_left (fun m => pos.not_ge (B.flat_top P m)))
  rcases hq with h|h
  · rw [e,B.fixed (B.flat_top P h)] at z less
    linarith [h.2.2 z i hi]
  obtain ⟨_,j,_,_,more⟩ := B.tuck_hit P h
  rw [e] at less
  obtain rfl := B.distinct (p := B.tuck q) (i := i) (j := j)
    (by linarith [B.size]) (by linarith [h.1,B.size])
  linarith

theorem tuck_inj : InjOn B.tuck (B.skin P 0) := by
  intro p hp q hq e
  have same := (B.recoverZ P hp hq e).antisymm (B.recoverZ P hq hp e.symm)
  rcases le_total (p 2) 0 with lo|hi
  · rwa [B.fixed lo,B.fixed (same ▸ lo : q 2 ≤ 0)] at e
  have small := move_size hi (B.limits P hp).2
  unfold tuck at e
  rw [← same] at e
  ext i; fin_cases i
  · exact (B.xs.strict (by linarith [B.size] : |drift (p 2)| ≤ _)).injective (congrArg (· 0) e)
  · exact (B.ys.half.strict small).injective (congrArg (· 1) e)
  exact same

def slate : B.skin P 0 ≃ₜ B.field P :=
  let _ : CompactSpace (B.skin P 0) := isCompact_iff_compactSpace.mp (B.compact P)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ((show BijOn B.tuck (B.skin P 0) (B.field P) from
      ⟨B.tuck_into P,B.tuck_inj P,B.tuck_onto P⟩).bijective))
    ((B.tuck_cont.comp continuous_subtypeVal).subtype_mk _)

def strokes := {p : Space | p 2 = 0 ∧ ∃ j b, (∃ l : Fin (P.sizes b j), p 1 = B.atY j l) ∧
  (P.split j = true → 0 ≤ signed b (p 0))}

lemma fixed_mark (j : Fin k) {i : ℕ} (hi : i < R*R) (u : ℝ) :
    B.ys.half.slide u (B.atY j i) = B.atY j i := by
  have d : |B.atY j i - B.site j| ≤ L R/2 := by
    obtain ⟨lo,up⟩ := (Slot.bounds B.positive hi).2.2
    rw [atY,add_sub_cancel_left,abs_of_nonneg lo]; unfold L; linarith [Nat.cast_nonneg (α := ℝ) R]
  have bound (l x) (eq : |x-B.site l| = L R) : L R/2 ≤ |B.atY j i-x| := by
    by_cases e : j = l
    · subst l; linarith [abs_sub_le x (B.atY j i) (B.site j),abs_sub_comm x (B.atY j i)]
    linarith [B.far e,B.size,abs_sub_le (B.site j) (B.atY j i) (B.site l),
      abs_sub_comm (B.site j) (B.atY j i),abs_sub_le (B.atY j i) x (B.site l)]
  apply B.ys.half.fixed
  · rintro x (hx|⟨l,rfl⟩)
    · rw [show x = D from hx]
      linarith [(abs_le.mp d).2,(abs_le.mp (B.width j)).2,B.room,B.size,neg_le_abs (B.atY j i-D)]
    exact bound l _ (by simp [abs_of_pos B.size])
  rintro _ (rfl|⟨l,rfl⟩)
  · linarith [(abs_le.mp d).1,(abs_le.mp (B.width j)).1,B.room,B.size,le_abs_self (B.atY j i- -D)]
  exact bound l _ (by simp [abs_of_pos B.size])

lemma sign (b : Bool) {u x : ℝ} (small : |u| ≤ L R/32) :
    0 ≤ signed b (B.xs.slide u x) ↔ 0 ≤ signed b x := by
  have zero : B.xs.slide u 0 = 0 := B.xs.fixed
    (by rintro _ rfl; simp [abs_of_pos B.size]) (by rintro _ rfl; simp [abs_of_pos B.size]) u
  cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,neg_nonneg]
  · simpa only [zero] using (B.xs.strict small).le_iff_le (a := x) (b := 0)
  simpa only [zero] using (B.xs.strict small).le_iff_le (a := 0) (b := x)

#print axioms tuck_inj
#print axioms fixed_mark

end Diao.Rack
end
