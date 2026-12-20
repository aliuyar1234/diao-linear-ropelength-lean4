module

public import Diao.Collar

/-!
All row reversals at once, including a first row split across the chosen
cut in the cyclic list. During a reversal the ordinates need not be
monotone. Translate back by five *while* sliding: this does not change
any difference within the same row. The two-state flag is per row,
not per window.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

structure Bead where
  a : ℝ
  H : ℝ
  p : ℝ
  flip : Bool

variable {S s t d : ℝ} {n : ℕ}

namespace Bead

def Valid (S : ℝ) (b : Bead) : Prop :=
  5 ≤ b.a ∧ b.a + 6 ≤ 16*S ∧ 1 ≤ b.H ∧ b.H + 9 ≤ S/4 ∧
    b.H ≤ S/8 ∧ 0 ≤ b.p ∧ b.p ≤ b.H

def Follows (b c : Bead) (d : ℝ) : Prop :=
  b.a + 15 ≤ c.a + d ∨ (b.a = c.a + d ∧ b.H = c.H ∧ b.flip = c.flip ∧ b.p + 4 ≤ c.p)

def slide (b : Bead) (t : ℝ) := if b.flip then t else 0
def step (b : Bead) (t : ℝ) := b.p + (b.H + 4)*b.slide t
def atTime (b : Bead) (t : ℝ) : ℝ × ℝ :=
  let q := hairpin b.H (b.step t)
  (b.a + q.1 - 5*b.slide t,q.2)

variable {b c : Bead}

lemma start (h : Valid S b) : b.atTime 0 = (b.a+b.p/b.H,b.p) := by
  obtain ⟨_,_,hH,_,_,hp,hq⟩ := h
  simp [atTime,step,slide,(hairpin_ends hH hp hq).1]

lemma finish (h : Valid S b) :
    b.atTime 1 = (b.a+b.p/b.H,if b.flip then b.H-b.p else b.p) := by
  obtain ⟨_,_,hH,_,_,hp,hq⟩ := h
  by_cases ht : b.flip
  · simp [atTime,step,slide,ht,(hairpin_ends hH hp hq).2]; ring
  simp [atTime,step,slide,ht,(hairpin_ends hH hp hq).1]

private lemma leg_range (h : 1 ≤ s) (ht : t ∈ Icc 0 (2*s+4)) :
    (hairpin s t).1 ∈ Icc 0 6 ∧ (hairpin s t).2 ∈ Icc 0 s := by
  have pos : 0 < s := by linarith
  have h' : 0 ≤ down s t ∧ down s t ≤ up s t := by
    exact ⟨le_max_right _ _,max_le (le_min (by linarith) (by linarith [ht.2]))
      (le_min ht.1 pos.le)⟩
  have a : up s t ≤ s := min_le_right _ _
  have b : bridge s t ∈ Icc 0 4 := ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩
  have u : (up s t + down s t)/s ≤ 2 := (div_le_iff₀ pos).mpr (by linarith [h'.2])
  exact ⟨⟨add_nonneg (div_nonneg (by linarith [h'.1,h'.2]) pos.le) b.1,by
    dsimp only [hairpin]; linarith [b.2]⟩,sub_nonneg.mpr h'.2,by dsimp only [hairpin]; linarith [h'.1]⟩

lemma bound (h : Valid S b) (ht : t ∈ Icc 0 1) :
    (b.atTime t).1 ∈ Icc (b.a-5) (b.a+6) ∧ (b.atTime t).2 ∈ Icc 0 (S/8) := by
  obtain ⟨_,_,a,_,u,hp,hq⟩ := h
  have hr : b.slide t ∈ Icc 0 1 := by unfold slide; split; exact ht; norm_num
  have g : b.step t ∈ Icc 0 (2*b.H+4) := by
    unfold step
    have k : 0 < b.H+4 := by linarith
    exact ⟨add_nonneg hp (mul_nonneg k.le hr.1),by linarith [mul_le_of_le_one_right k.le hr.2]⟩
  obtain ⟨⟨x,y⟩,v,w⟩ := leg_range a g
  exact ⟨by simp only [atTime,mem_Icc]; constructor <;> linarith [hr.1,hr.2],v,w.trans u⟩

private lemma unit_speed (h : 1 ≤ d) (s t : ℝ) :
    dist (hairpin d s) (hairpin d t) ≤ |s-t| := by
  wlog lt : t ≤ s generalizing s t
  · rw [dist_comm,abs_sub_comm]; exact this _ _ (le_of_not_ge lt)
  rcases lt.eq_or_lt with e|lt
  · simp [e]
  obtain ⟨lo,hi,_⟩ := hairpin_control h lt
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_pos lo,abs_of_pos (sub_pos.mpr lt)]
  exact hi

lemma speed (h : Valid S b) (s t : ℝ) :
    dist (b.atTime s) (b.atTime t) ≤ S/4*|s-t| := by
  have a := h.2.2.1
  have hr : |b.slide s - b.slide t| ≤ |s-t| := by unfold slide; split <;> simp
  have hs : |b.step s-b.step t| ≤ (b.H+4)*|s-t| := by
    rw [step,step,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (by linarith : 0 < b.H+4)]
    exact mul_le_mul_of_nonneg_left hr (by linarith)
  have g := (unit_speed a (b.step s) (b.step t)).trans hs
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le] at g
  have le := mul_le_mul_of_nonneg_right h.2.2.2.1 (abs_nonneg (s-t))
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  simp only [atTime]
  exact max_le (abs_le.mpr ⟨by linarith [g.1.1,(abs_le.mp hr).2],
    by linarith [g.1.2,(abs_le.mp hr).1]⟩) (by linarith [g.2,abs_nonneg (s-t)])

lemma gap (hb : Valid S b) (hc : Valid S c) (f : Follows b c d) (ht : t ∈ Icc 0 1) :
    let x := (c.atTime t).1+d-(b.atTime t).1
    0 < x ∧ 2 ≤ max x |(c.atTime t).2-(b.atTime t).2| := by
  rcases f with far|⟨eq,g,k,hp⟩
  · have hi := (bound hb ht).1.2
    have lo := (bound hc ht).1.1
    exact ⟨by linarith,le_trans (by linarith : 2 ≤ (c.atTime t).1+d-(b.atTime t).1)
      (le_max_left _ _)⟩
  have e : b.slide t = c.slide t := by rw [slide,slide,k]
  have h : 4 ≤ c.step t - b.step t := by rw [step,step,g,e]; linarith
  have pos : b.step t < c.step t := by linarith
  obtain ⟨lo,_,sep⟩ := hairpin_control hc.2.2.1 pos
  dsimp only [atTime]
  rw [g,e,show c.a+(hairpin c.H (c.step t)).1-5*c.slide t+d-
    (b.a+(hairpin c.H (b.step t)).1-5*c.slide t) =
    (hairpin c.H (c.step t)).1-(hairpin c.H (b.step t)).1 by rw [eq]; ring]
  exact ⟨lo,sep h⟩

lemma rising (hb : Valid S b) (hc : Valid S c) (f : Follows b c d) :
    OrderedGap 8 ((c.atTime 0).1+d-(b.atTime 0).1) ((c.atTime 0).2-(b.atTime 0).2) := by
  refine ⟨(gap hb hc f (left_mem_Icc.mpr zero_le_one)).1,?_⟩
  rw [start hb,start hc]
  dsimp only
  rcases f with far|⟨_,_,_,hp⟩
  · have low := div_nonneg hc.2.2.2.2.2.1 (zero_le_one.trans hc.2.2.1)
    have hi := (div_le_one (zero_lt_one.trans_le hb.2.2.1)).mpr hb.2.2.2.2.2.2
    intro; linarith
  intro; linarith

end Bead

structure Rows (S : ℝ) (b : Fin n → Bead) : Prop where
  valid : ∀ i, Bead.Valid S (b i)
  follows : ∀ i j, i < j → Bead.Follows (b i) (b j) 0 ∧ Bead.Follows (b j) (b i) (8*S)

namespace Rows

variable {b : Fin n → Bead} (h : Rows S b)

def read (b : Fin n → Bead) (t : ℝ) := fun i => (b i).atTime t

include h

lemma order (ht : t ∈ Icc 0 1) : Rim S 0 (read b t) := by
  constructor
  · intro i
    obtain ⟨⟨a,c⟩,u⟩ := Bead.bound (h.valid i) ht
    exact ⟨⟨le_trans (by linarith [(h.valid i).1]) a,c.trans (h.valid i).2.1⟩,u⟩
  intro i j lt
  obtain ⟨a,c⟩ := h.follows i j lt
  have p := (Bead.gap (h.valid i) (h.valid j) a ht).1
  have q := (Bead.gap (h.valid j) (h.valid i) c ht).1
  simp only [OrderedGap,read]
  exact ⟨⟨by linarith,fun l => by linarith⟩,by linarith,fun l => by linarith⟩

lemma rising : Rim S 8 (read b 0) := by
  refine ⟨(h.order (left_mem_Icc.mpr zero_le_one)).bounds,?_⟩
  intro i j lt
  obtain ⟨a,c⟩ := h.follows i j lt
  refine ⟨by simpa only [read,add_zero] using Bead.rising (h.valid i) (h.valid j) a,?_⟩
  rw [show 8*S-((read b 0 j).1-(read b 0 i).1) =
    (read b 0 i).1+8*S-(read b 0 j).1 by ring]
  exact Bead.rising (h.valid j) (h.valid i) c

theorem separated (hs : 0 < S) (ht : t ∈ Icc 0 1) (i j : Fin n) (ne : i ≠ j) :
    1/2 ≤ dist (Square.marks S (read b t) i) (Square.marks S (read b t) j) := by
  wlog lt : i < j generalizing i j
  · rw [dist_comm]; exact this j i ne.symm (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)
  let p := read b t
  obtain ⟨k,hk⟩ := Square.inverse hs ((h.order ht).bounds j).2 ((h.order ht).bounds i).2
    (p j).1 (p i).1
  have sep : 2 ≤ dist ((p j).1 + k*(8*S),(p j).2) (p i) := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    obtain ⟨a,c⟩ := h.follows i j lt
    rcases le_or_gt 0 k with z|z
    · have le : 0 ≤ (k:ℝ) := by exact_mod_cast z
      exact (Bead.gap (h.valid i) (h.valid j) a ht).2.trans
        (max_le_max (le_trans (by dsimp only [p,read]; linarith [mul_nonneg le hs.le])
          (le_abs_self _)) le_rfl)
    have le : (k:ℝ)+1 ≤ 0 := by exact_mod_cast Int.add_one_le_of_lt z
    rw [abs_sub_comm (p j).2]
    have mul := mul_nonpos_of_nonpos_of_nonneg le hs.le
    exact (Bead.gap (h.valid j) (h.valid i) c ht).2.trans
      (max_le_max (le_trans (by dsimp only [p,read]; linarith only [mul]) (neg_le_abs _)) le_rfl)
  rw [dist_comm]
  unfold Square.marks
  unfold p at *
  linarith only [sep.trans hk]

end Rows

#print axioms Bead.finish
#print axioms Bead.speed
#print axioms Rows.rising
#print axioms Rows.separated

end Diao
end
