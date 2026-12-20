module

public import Diao.Pad

/-! A flattened perforated cylinder reads the signals exactly. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Signals
open Rack Plot
open Diagram (Grid)
open Surgery (Sphere)

variable {J : Type} [Finite J] {q R : ℕ} {D d r : ℝ} {P : Signals q J}
  {B : Rack R (2*Nat.card J+1) D} {p : Space} {U : Set Sphere}

def remnant (P : Signals q J) (d r : ℝ) := {z : Grid | ∀ j, z ∉ interior (P.box d r j)}

lemma normal (x : ℝ) : ∃ b, 0 ≤ signed b x := by
  rcases le_total 0 x with h|h
  · exact ⟨true,h⟩
  exact ⟨false,neg_nonneg.mpr h⟩

namespace Reed
variable (a : P.Reed B d r) (u : Drum R D r) (cap : P.Capacity R)

lemma field (hp : p ∈ barrel D) : p ∈ B.field (table cap) ↔ a.grid u p ∈ P.remnant d r := by
  constructor
  · intro h j bad
    obtain ⟨z,t⟩ := (a.groups u hp j).2.mp bad
    exact t.not_ge (h.2 z _ (P.fork j))
  intro h
  refine ⟨hp,fun z t w => ?_⟩
  obtain ⟨j,rfl⟩ := (P.flagged t).mp w
  exact le_of_not_gt fun l => h j ((a.groups u hp j).2.mpr ⟨z,l⟩)

lemma range_x (hp : p ∈ barrel D) : |(a.grid u p).1| ≤ 2*r :=
  abs_le.mpr ((u.along _).mpr (abs_le.mp hp.1))

include cap in
lemma line_at (hp : p ∈ barrel D) (k : |(a.grid u p).1| ≤ 3*r) {b t w}
    (good : 0 ≤ signed b (p 0)) (m : w ∈ P.group b t) (outer : P.flag t = true → r ≤ |(a.grid u p).1|) :
    (a.grid u p).2 = P.mid w.1 + w.2*(a.grid u p).1 ↔ p 1 = P.place B b t w ∧ p 2 = 0 := by
  rw [← a.wires _ k b ((u.sign _ _).mpr good) t w m outer]
  exact a.top u hp (B.lane_bounds t ((B.band_iff t _).mp (place_in m cap)).le)

lemma note (h : P.Slim d r) (hp : p ∈ B.field (table cap)) {b} (good : 0 ≤ signed b (p 0)) :
    P.hits b (a.grid u p).1 (a.grid u p).2 ↔ p ∈ B.strokes (table cap) := by
  have k : |(a.grid u p).1| ≤ 3*r := by linarith [a.range_x u hp.1,h.pos]
  constructor
  · rintro ⟨i,v,m,e⟩
    have mem : (i,v) ∈ P.group b (P.bin i) := ⟨rfl,m⟩
    have out : P.flag (P.bin i) = true → r ≤ |(a.grid u p).1| := by
      intro n
      obtain ⟨j,eq⟩ := (P.flagged _).mp n
      obtain rfl := (P.odd_only i j).mp eq.symm
      refine le_of_not_gt fun l => (a.field u cap hp.1).mp hp j ((inner_box _ _).mpr ⟨l,?_⟩)
      rw [e,add_sub_cancel_left]; exact h.tilt _ _ _ m _ k
    obtain ⟨l,z⟩ := (a.line_at u cap hp.1 k good mem out).mp e
    exact ⟨z,P.bin i,b,⟨⟨_,by rw [sizes]; exact rank_lt mem⟩,l⟩,fun _ => good⟩
  rintro ⟨z,t,c,⟨j,eq⟩,side⟩
  have jm := j.isLt.trans_eq (sizes cap c t)
  have far (n : P.flag t = true) : aperture R ≤ |p 0| := by
    have l := hp.2 z t n
    simp only [footDist,Prod.norm_def,Real.norm_eq_abs,le_max_iff] at l
    rw [eq] at l
    exact l.resolve_right (not_le.mpr ((B.band_iff t _).mp (B.mark_band t (jm.trans_le (cap _ _)))))
  have jm' : j.val < (P.group b t).ncard := by
    cases e : P.flag t
    · rwa [P.same_group e b c]
    have nz := abs_pos.mp (B.hole_pos.trans_le (far e))
    have same : b = c := by
      have := side e
      cases b <;> cases c <;> simp only [signed,ite_true,ite_false,Bool.false_eq_true,
        neg_nonneg] at good this <;> grind
    rwa [same]
  obtain ⟨w,m,rank⟩ := P.rank_full b t jm'
  have out : P.flag t = true → r ≤ |(a.grid u p).1| := fun n =>
    le_of_not_gt fun x => (far n).not_gt ((u.strict _).mp x)
  exact ⟨w.1,w.2,m.2,(a.line_at u cap hp.1 k good m out).mpr ⟨by rw [place,rank,eq],z⟩⟩

theorem drawing {f : Grid → Sphere} (h : P.Slim d r) (lines : P.Exact r f U)
    (hp : p ∈ B.field (table cap)) : f (a.grid u p) ∈ U ↔ p ∈ B.strokes (table cap) := by
  have k : |(a.grid u p).1| ≤ 3*r := by linarith [a.range_x u hp.1,h.pos]
  obtain ⟨b,good⟩ := normal (p 0)
  refine (lines _ k _ (Ico_subset_Icc_self (a.range u p)) b ((u.sign _ _).mpr good) ?_).trans
    (a.note u cap h hp good)
  intro j e
  apply (a.field u cap hp.1).mp hp j
  rw [show a.grid u p = _ from e,inner_box]
  simpa using And.intro h.pos h.width

#print axioms drawing

end Reed
end Diao.Signals
end
