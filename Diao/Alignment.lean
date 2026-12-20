module

public import Diao.Ordinal

/-! At a fixed transverse coordinate match the teeth and both ends
of every split slot. These data have exactly the same strict order
on the square cylinder and on the cut. -/

@[expose] public section

open Set Function

noncomputable section
namespace Diao
open Rack

def azimuth (D y : ℝ) := (y+D)/(8*D)

lemma azimuth_inc {D : ℝ} (h : 0 < D) : StrictMono (azimuth D) := fun _ _ l =>
  div_lt_div_of_pos_right (add_lt_add_left l _) (by positivity)

lemma azimuth_bounds {y D : ℝ} (h : 0 < D) (k : |y| ≤ D/2) : azimuth D y ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨l,u⟩ := abs_le.mp k
  exact ⟨div_pos (by linarith) (by positivity),(div_lt_one (by positivity : 0 < 8*D)).mpr (by linarith)⟩

lemma Rack.lane_bounds {R k : ℕ} {D y : ℝ} (B : Rack R k D) (t : Fin k)
    (m : |y-B.site t| ≤ aperture R) : |y| ≤ D/2 := by
  unfold aperture at m
  linarith [abs_sub_abs_le_abs_sub y (B.site t),B.width t,B.size,B.room]

lemma Rack.hole_pos {R k : ℕ} {D : ℝ} (B : Rack R k D) : 0 < aperture R := by
  unfold aperture; linarith [B.size]

namespace Signals

variable {q R : ℕ} {J : Type} [Finite J] (P : Signals q J)
  {D d r x : ℝ} (B : Rack R (2*Nat.card J+1) D)

def place (b t a) := B.atY t (P.rank b t a)

def Align (b : Bool) (d x : ℝ) (t : Bin J) (y z : ℝ) :=
  (∃ j, P.bin (.inr j) = t ∧ ∃ c : Bool, y = B.site t + signed c (aperture R) ∧
    z = P.mid (.inr j) + signed c d) ∨
  (∃ a ∈ P.group b t, y = P.place B b t a ∧ z = P.mid a.1 + a.2*x)

variable {P B} {t u : Bin J} {b : Bool} {y z y' z' : ℝ}
  (cap : P.Capacity R) (h : P.Slim d r) (k : |x| ≤ 3*r)

lemma place_in {a} (m : a ∈ P.group b t) (c : P.Capacity R) :
    P.place B b t a ∈ B.band t := B.mark_band _ ((rank_lt m).trans_le (c _ _))

include cap h k in
lemma Align.location (m : P.Align B b d x t y z) :
    |y-B.site t| ≤ aperture R ∧ ∃ i, P.bin i = t ∧ z ∈ Icc (P.mid i-d) (P.mid i+d) := by
  rcases m with ⟨j,e,c,rfl,rfl⟩|⟨a,m,rfl,rfl⟩
  · rw [add_sub_cancel_left,abs_signed,abs_of_pos B.hole_pos]
    refine ⟨le_rfl,_,e,?_⟩
    cases c <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,mem_Icc] <;>
      constructor <;> linarith [h.width]
  exact ⟨((B.band_iff _ _).mp (place_in m cap)).le,_,m.1,Ioo_subset_Icc_self (h.est m.2 k)⟩

include cap h k in
lemma Align.diff (m : P.Align B b d x t y z) (n : P.Align B b d x u y' z') (lt : t < u) :
    y < y' ∧ z < z' := by
  obtain ⟨a,i,rfl,l,s⟩ := m.location cap h k
  obtain ⟨c,j,rfl,p,q⟩ := n.location cap h k
  unfold aperture at a c
  exact ⟨by linarith [B.pitch _ _ lt,B.size,(abs_le.mp a).2,(abs_le.mp c).1],
    s.trans_lt ((h.gap _ _ (P.prior lt)).trans_le p)⟩

include h k in
lemma Slim.wires {a w} (side : 0 < signed b x) (m : a ∈ P.group b t) (n : w ∈ P.group b t)
    (lt : P.key b t a < P.key b t w) : P.mid a.1+a.2*x < P.mid w.1+w.2*x := by
  unfold key at lt; split at lt
  next e =>
    obtain ⟨j,rfl⟩ := (P.flagged _).mp e
    rw [(P.odd_only _ j).mp m.1,(P.odd_only _ j).mp n.1]
    cases b <;> simp [signed] at side lt
    · exact add_lt_add_right (mul_lt_mul_of_neg_right lt side) _
    exact add_lt_add_right (mul_lt_mul_of_pos_right lt side) _
  exact h.separation m.2 n.2 k lt

include cap h k in
lemma Align.same (m : P.Align B b d x t y z) (n : P.Align B b d x t y' z') (side : 0 < signed b x) :
    y < y' ↔ z < z' := by
  have within {j a} (e : P.bin (.inr j) = t) (u : a ∈ P.group b t) :
      P.place B b t a ∈ B.band t ∧ P.mid a.1 + a.2*x ∈ Ioo (P.mid (.inr j)-d) (P.mid (.inr j)+d) := by
    have f := (P.odd_only _ j).mp (u.1.trans e.symm)
    exact ⟨place_in u cap,by rw [← f]; exact h.est u.2 k⟩
  rcases m with ⟨j,e,c,rfl,rfl⟩|⟨a,m,rfl,rfl⟩ <;> rcases n with ⟨i,l,f,rfl,rfl⟩|⟨w,n,rfl,rfl⟩
  · obtain rfl := Sum.inr.inj ((P.odd_only _ i).mp (e.trans l.symm))
    cases c <;> cases f <;> simp [signed,h.width,B.hole_pos]
    exact iff_of_false (by linarith [B.hole_pos]) (by linarith [h.width])
  · obtain ⟨⟨s,p⟩,a,v⟩ := within e n
    cases c
    · exact iff_of_true s a
    exact iff_of_false (not_lt_of_ge p.le) (not_lt_of_ge v.le)
  · obtain ⟨⟨s,p⟩,a,v⟩ := within l m
    cases f
    · exact iff_of_false (not_lt_of_ge s.le) (not_lt_of_ge a.le)
    exact iff_of_true p v
  have inc {u v} (a : u ∈ P.group b t) (l : P.key b t u < P.key b t v) :
      P.place B b t u < P.place B b t v := add_lt_add_right (Slot.increasing B.positive (rank_inc a l)) _
  rcases lt_trichotomy (P.key b t a) (P.key b t w) with l|l|l
  · exact iff_of_true (inc m l) (h.wires k side m n l)
  · rw [P.key_inj _ _ m n l]; simp
  exact iff_of_false (inc n l).not_gt (h.wires k side n m l).not_gt

include cap h k in
lemma Align.order (m : P.Align B b d x t y z) (n : P.Align B b d x u y' z') (side : 0 < signed b x) :
    y < y' ↔ z < z' := by
  rcases lt_trichotomy t u with l|rfl|l
  · exact iff_of_true (m.diff cap h k n l).1 (m.diff cap h k n l).2
  · exact m.same cap h k n side
  exact iff_of_false (n.diff cap h k m l).1.not_gt (n.diff cap h k m l).2.not_gt

include cap h k in
theorem align (B : Rack R (2*Nat.card J+1) D) (side : 0 < signed b x) :
    ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ e 1 = 1 ∧ ∀ t y z, P.Align B b d x t y z → e (azimuth D y) = z := by
  classical
  let A (u z : ℝ) := ∃ t y, azimuth D y = u ∧ P.Align B b d x t y z
  let S := {u | ∃ z, A u z}
  have fin : S.Finite := by
    let T (t : Bin J) := (range fun c => azimuth D (B.site t + signed c (aperture R))) ∪
      (azimuth D ∘ P.place B b t) '' P.group b t
    have f : (⋃ t, T t).Finite := finite_iUnion fun t => (finite_range _).union ((P.finite_group b t).image _)
    refine f.subset ?_
    rintro _ ⟨z,t,y,rfl,m⟩
    refine mem_iUnion.mpr ⟨t,?_⟩
    rcases m with ⟨_,_,c,rfl,_⟩|⟨a,v,rfl,_⟩
    · exact .inl (mem_range_self c)
    exact .inr ⟨a,v,rfl⟩
  have bounds {u z} (m : A u z) : u ∈ Ioo (0:ℝ) 1 ∧ z ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨t,y,rfl,m⟩ := m
    obtain ⟨l,i,_,a,c⟩ := m.location cap h k
    exact ⟨azimuth_bounds B.endFace.pos (B.lane_bounds t l),
      (sub_pos.mpr (h.bounds i).1).trans_le a,c.trans_lt (h.bounds i).2⟩
  have inc {u z v w} (a : A u z) (c : A v w) : u < v ↔ z < w := by
    obtain ⟨_,_,rfl,m⟩ := a
    obtain ⟨_,_,rfl,n⟩ := c
    exact (azimuth_inc B.endFace.pos).lt_iff_lt.trans (m.order cap h k n side)
  choose! f ok using (show ∀ u ∈ S, ∃ z, A u z from fun _ m => m)
  obtain ⟨e,hit,off⟩ := Paint.interpolate (f := f) fin (fun _ m => (bounds (ok _ m)).1)
    (fun _ m => (bounds (ok _ m)).2) (fun _ a _ c => (inc (ok _ a) (ok _ c)).mp)
  refine ⟨e,off 0 (by simp),off 1 (by simp),fun t y z m => ?_⟩
  have a : A (azimuth D y) z := ⟨_,_,rfl,m⟩
  have u : azimuth D y ∈ S := ⟨_,a⟩
  rw [hit u]
  exact le_antisymm (le_of_not_gt ((inc a (ok _ u)).not.mp (lt_irrefl _)))
    (le_of_not_gt ((inc (ok _ u) a).not.mp (lt_irrefl _)))

#print axioms align

end Signals
end Diao
end
