module

public import Diao.Pitch

/-! In a convex chart all exchanges passing on the right give the
same test. The paths need not be smooth or even simple. -/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao.Bearing
open Diagram (Grid)

variable {S : Set Grid} {f : Grid → ℂ} {u v a b : Time → Grid}

def chord (f : Grid → ℂ) (u v : Time → Grid) (t : Time) := f (u t)-f (v t)

structure Pair (S : Set Grid) (u v : Time → Grid) : Prop where
  left : Continuous u
  right : Continuous v
  inL : ∀ t, u t ∈ S
  inR : ∀ t, v t ∈ S
  endL : u 1 = v 0
  endR : v 1 = u 0

structure Run (S : Set Grid) (u v : Time → Grid) : Prop extends Pair S u v where
  start : (u 0).2 < (v 0).2
  pass : ∀ t, t ≠ 0 → t ≠ 1 → (v t).1 < (u t).1

structure Patch (f : Grid → ℂ) (S : Set Grid) : Prop where
  cv : Convex ℝ S
  cont : ContinuousOn f S
  inj : InjOn f S

lemma Pair.anti (w : Pair S u v) (f : Grid → ℂ) : chord f u v 1 = -chord f u v 0 := by
  simp only [chord,w.endL,w.endR,neg_sub]

lemma Run.ne (w : Run S u v) (t) : u t ≠ v t := by
  by_cases z : t = 0
  · subst t; exact fun h => w.start.ne (congrArg Prod.snd h)
  by_cases o : t = 1
  · subst t; rw [w.endL,w.endR]; exact fun h => w.start.ne (congrArg Prod.snd h.symm)
  exact fun h => (w.pass t z o).ne (congrArg Prod.fst h.symm)

lemma Run.valid (w : Run S u v) (h : Patch f S) :
    Continuous (chord f u v) ∧ ∀ t, chord f u v t ≠ 0 :=
  ⟨(h.cont.comp_continuous w.left w.inL).sub (h.cont.comp_continuous w.right w.inR),
    fun t => sub_ne_zero.mpr (fun e => w.ne t (h.inj (w.inL _) (w.inR _) e))⟩

def blend (u a : Time → Grid) (p : Time × Time) :=
  (1-p.1.val) • u p.2 + p.1.val • a p.2

lemma Pair.mix (w : Pair S u v) (z : Pair S a b) (cv : Convex ℝ S) (s : Time) :
    Pair S (fun t => blend u a (s,t)) (fun t => blend v b (s,t)) := by
  have m {p q} (i : p ∈ S) (j : q ∈ S) := cv i j (sub_nonneg.mpr s.property.2)
    s.property.1 (sub_add_cancel 1 s.val)
  have c {l k : Time → Grid} (a : Continuous l) (b : Continuous k) :
      Continuous (fun t => blend l k (s,t)) := by unfold blend; fun_prop
  exact ⟨c w.left z.left,c w.right z.right,
    fun t => m (w.inL t) (z.inL t),fun t => m (w.inR t) (z.inR t),
    by simp [blend,w.endL,z.endL],by simp [blend,w.endR,z.endR]⟩

lemma Run.mix (w : Run S u v) (z : Run S a b) (cv : Convex ℝ S) (s : Time) :
    Run S (fun t => blend u a (s,t)) (fun t => blend v b (s,t)) := by
  have strict {x y p q : ℝ} (l : x < y) (r : p < q) :
      (1-s.val)*x+s.val*p < (1-s.val)*y+s.val*q := by
    rcases s.property.1.eq_or_lt with e|h
    · rw [← e]; simpa
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr s.property.2))
      (mul_lt_mul_of_pos_left r h)
  exact ⟨w.toPair.mix z.toPair cv s,strict w.start z.start,
    fun t i j => strict (w.pass t i j) (z.pass t i j)⟩

lemma Patch.follow (h : Patch f S) (w : Pair S u v) (z : Pair S a b)
    (ne : ∀ p, blend u a p ≠ blend v b p) : Up (chord f u v) ↔ Up (chord f a b) := by
  let F p := f (blend u a p) - f (blend v b p)
  have c {u a : Time → Grid} (hu : Continuous u) (ha : Continuous a) : Continuous (blend u a) := by
    unfold blend; fun_prop
  have m := w.mix z h.cv
  have cont : Continuous F :=
    (h.cont.comp_continuous (c w.left z.left) (fun p => (m p.1).inL p.2)).sub
      (h.cont.comp_continuous (c w.right z.right) (fun p => (m p.1).inR p.2))
  have nz (p) : F p ≠ 0 := sub_ne_zero.mpr fun e => ne p
    (h.inj ((m p.1).inL p.2) ((m p.1).inR p.2) e)
  unfold chord
  simpa [F,blend] using across cont nz (fun s => (m s).anti f)

theorem Patch.test (h : Patch f S) (w : Run S u v) (z : Run S a b) :
    Up (chord f u v) ↔ Up (chord f a b) :=
  h.follow w.toPair z.toPair (fun p => (w.mix z h.cv p.1).ne p.2)

#print axioms Patch.test

end Diao.Bearing
end
