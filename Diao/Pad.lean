module

public import Diao.Drum

/-! Pull the rectangular apertures back to the flat square holes.
The real angular representative is used only for set membership. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao
open Rack Plot Paint.Circular
open Diagram (Grid)

variable {J : Type} [Finite J] {q R : ℕ} {D d r : ℝ} {P : Signals q J}
  {B : Rack R (2*Nat.card J+1) D} {p : Space}

namespace Rack.Drum
variable (u : Drum R D r)

lemma narrow (x) : |u.axis x| ≤ r ↔ |x| ≤ aperture R := by
  rw [abs_le,abs_le]
  simpa only [show u.axis (-aperture R) = -r from u.rim false,
    show u.axis (aperture R) = r from u.rim true] using and_congr
      (u.axis.le_iff_le (x := -aperture R) (y := x)) (u.axis.le_iff_le (x := x) (y := aperture R))

lemma strict (x) : |u.axis x| < r ↔ |x| < aperture R := by
  rw [abs_lt,abs_lt]
  simpa only [show u.axis (-aperture R) = -r from u.rim false,
    show u.axis (aperture R) = r from u.rim true] using and_congr
      (u.axis.lt_iff_lt (x := -aperture R) (y := x)) (u.axis.lt_iff_lt (x := x) (y := aperture R))

lemma sign (x b) : 0 ≤ signed b (u.axis x) ↔ 0 ≤ signed b x := by
  cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,neg_nonneg]
  · simpa only [u.zero] using u.axis.le_iff_le (x := x) (y := 0)
  simpa only [u.zero] using u.axis.le_iff_le (x := 0) (y := x)

lemma reading (hp : p ∈ barrel D) {y} (m : |y| ≤ D/2) (h : 0 < D) :
    coord (u.turn p) = azimuth D y ↔ p 1 = y ∧ p 2 = 0 := by
  rw [← u.top _ hp y m]
  exact ⟨fun e => (rep _).2.symm.trans (congrArg _ e),fun e =>
    Paint.Circular.inj (rep _).1 (Ioo_subset_Ico_self (azimuth_bounds h m)) ((rep _).2.trans e)⟩

end Rack.Drum

namespace Signals.Reed
variable (a : P.Reed B d r) (u : Drum R D r)

def grid (p : Space) : Grid := (u.axis (p 0),a.y (u.axis (p 0)) (coord (u.turn p)))

lemma point (p) : u.point a.toPencil p = wrap (a.grid u p) := by
  refine Prod.ext rfl ?_
  exact (congrArg (a.angle _) (rep _).2.symm).trans (a.coe _ (rep _).1)

lemma range (p) : (a.grid u p).2 ∈ Ico (0:ℝ) 1 := a.inside _ (rep _).1

lemma top (hp : p ∈ barrel D) {y} (m : |y| ≤ D/2) :
    (a.grid u p).2 = a.y (u.axis (p 0)) (azimuth D y) ↔ p 1 = y ∧ p 2 = 0 :=
  (a.inc _).injective.eq_iff.trans (u.reading hp m B.endFace.pos)

lemma bands (hp : p ∈ barrel D) (j : J) :
    let s := B.site (P.bin (.inr j))
    let z := (a.grid u p).2-P.mid (.inr j)
    (|z| ≤ d ↔ p 2 = 0 ∧ |p 1-s| ≤ aperture R) ∧ (|z| < d ↔ p 2 = 0 ∧ |p 1-s| < aperture R) := by
  let t := P.bin (.inr j)
  let s := B.site t
  let v := coord (u.turn p)
  let f := a.y (u.axis (p 0))
  let c := P.mid (.inr j)
  have lo : f (azimuth D (s-aperture R)) = c-d := a.borders _ j false
  have hi : f (azimuth D (s+aperture R)) = c+d := a.borders _ j true
  have l : |f v-c| ≤ d ↔ v ∈ Icc (azimuth D (s-aperture R)) (azimuth D (s+aperture R)) := by
    rw [abs_le,mem_Icc,← (a.inc (u.axis (p 0))).le_iff_le (a := azimuth D _) (b := v),
      ← (a.inc (u.axis (p 0))).le_iff_le (a := v) (b := azimuth D _)]
    change _ ↔ f _ ≤ f v ∧ f v ≤ f _
    rw [lo,hi]; constructor <;> rintro ⟨k,m⟩ <;> constructor <;> linarith
  have inc := azimuth_inc B.endFace.pos
  have closed : |f v-c| ≤ d ↔ p 2 = 0 ∧ |p 1-s| ≤ aperture R := by
    rw [l]
    constructor
    · intro k
      have co : Continuous (azimuth D) := by unfold azimuth; fun_prop
      obtain ⟨y,hy,e⟩ := intermediate_value_Icc (show s-aperture R ≤ s+aperture R by
        linarith [B.hole_pos]) co.continuousOn k
      have m : |y-s| ≤ aperture R := abs_le.mpr (by constructor <;> linarith [hy.1,hy.2])
      obtain ⟨rfl,h⟩ := (u.reading hp (B.lane_bounds t m) B.endFace.pos).mp e.symm
      exact ⟨h,m⟩
    rintro ⟨k,m⟩
    rw [show v = _ from (u.reading hp (B.lane_bounds t m) B.endFace.pos).mpr ⟨rfl,k⟩,
      mem_Icc,inc.le_iff_le,inc.le_iff_le]
    constructor <;> linarith [(abs_le.mp m).1,(abs_le.mp m).2]
  refine ⟨closed,?_⟩
  by_cases k : p 2 = 0 ∧ |p 1-s| ≤ aperture R
  · change |f v-c| < d ↔ p 2 = 0 ∧ |p 1-s| < aperture R
    have i := (a.inc (u.axis (p 0))).comp inc
    rw [and_iff_right k.1,show v = _ from (u.reading hp (B.lane_bounds t k.2) B.endFace.pos).mpr ⟨rfl,k.1⟩]
    have low := i.lt_iff_lt (a := s-aperture R) (b := p 1)
    have high := i.lt_iff_lt (a := p 1) (b := s+aperture R)
    change f _ < f _ ↔ _ at low high
    rw [lo] at low; rw [hi] at high
    rw [abs_lt,abs_lt]; constructor <;> rintro ⟨a,b⟩ <;> grind
  exact iff_of_false (fun m => k (closed.mp m.le)) (fun m => k ⟨m.1,m.2.le⟩)

lemma groups (hp : p ∈ barrel D) (j) :
    (a.grid u p ∈ P.box d r j ↔ p 2 = 0 ∧ B.footDist (P.bin (.inr j)) p ≤ aperture R) ∧
    (a.grid u p ∈ interior (P.box d r j) ↔ p 2 = 0 ∧ B.footDist (P.bin (.inr j)) p < aperture R) := by
  have l := a.bands u hp j
  rw [in_box,inner_box,l.1,l.2,show (a.grid u p).1 = u.axis (p 0) from rfl]
  simp only [u.strict,u.narrow,footDist,Prod.norm_def,Real.norm_eq_abs,max_lt_iff,max_le_iff]
  tauto

#print axioms groups

end Signals.Reed
end Diao
end
