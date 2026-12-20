module

public import Diao.Slots

/-!
From consecutive slots on the rim (either reading direction in each)
to actual profiles usable in `Belt.convert`. Empty slots need not be
removed. The centre of a slot is measured along the perimeter of the
base square, before making any folds.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

structure Bank (R : ℕ) where
  sites : Finset ℝ
  spacing : ∀ c ∈ sites, ∀ d ∈ sites, c ≠ d → 200*R ≤ |c-d|

variable {R n : ℕ} {S c d s : ℝ}

namespace Bank

variable (B : Bank R)

def relief (s : ℝ) := ∑ c ∈ B.sites, Slot.comb R (s-c)

@[fun_prop] lemma continuous : Continuous B.relief :=
  continuous_finsetSum _ fun _ _ => (Slot.continuous_comb _).comp (continuous_id.sub continuous_const)

lemma flat (h : ∀ c ∈ B.sites, 100*R ≤ |s-c|) : B.relief s = 0 :=
  Finset.sum_eq_zero fun c hc => Slot.off (h c hc)

lemma at_slot (hc : c ∈ B.sites) (h : |s-c| ≤ 100*R) : B.relief s = Slot.comb R (s-c) := by
  refine Finset.sum_eq_single_of_mem c hc ?_
  intro d hd ne
  apply Slot.off
  have tri := abs_sub_le c s d
  rw [abs_sub_comm c s] at tri
  linarith only [h,tri,B.spacing _ hc _ hd ne.symm]

lemma bound (hr : 0 < R) (s : ℝ) : B.relief s ∈ Icc (0:ℝ) (8*R) := by
  by_cases h : ∀ c ∈ B.sites, 100*R ≤ |s-c|
  · rw [B.flat h]; exact ⟨le_rfl,by positivity⟩
  push Not at h
  obtain ⟨c,hc,h⟩ := h
  rw [B.at_slot hc h.le]
  exact Slot.range hr _

end Bank

structure Face (R : ℕ) (S : ℝ) extends Bank R where
  positive : 0 < R
  room : 1000*R ≤ S
  ends : ∀ c ∈ sites, 100*R ≤ c ∧ c + 100*R ≤ 8*S

structure Seat where
  site : ℝ
  back : Bool
  i : ℕ

namespace Seat

def bead (R : ℕ) (p : Seat) : Bead :=
  if p.back then ⟨p.site - Slot.base R p.i - 1,Slot.H R,Slot.H R - Slot.z R p.i,true⟩
  else ⟨p.site + Slot.base R p.i,Slot.H R,Slot.z R p.i,false⟩

def offset (R : ℕ) (p : Seat) := if p.back then -Slot.x R p.i else Slot.x R p.i

def Before (p q : Seat) : Prop := p.site < q.site ∨ p.site = q.site ∧ p.back = q.back ∧
  if p.back then q.i < p.i else p.i < q.i

variable {p q : Seat}

lemma width (hr : 0 < R) (h : p.i < R*R) :
    |(bead R p).a - p.site| ≤ 20*R ∧ |offset R p| < 20*R := by
  obtain ⟨a,b,c,d⟩ := Slot.bounds hr h
  unfold bead offset
  split <;> dsimp only <;> simp only [abs_le,abs_lt] <;> constructor <;> constructor <;> linarith

lemma read (h : Bead.Valid S (bead R p)) : (bead R p).atTime 1 =
    (p.site + offset R p,Slot.z R p.i) := by
  have pos : Slot.H R ≠ 0 := by unfold Slot.H; positivity
  rw [Bead.finish h]
  unfold bead offset Slot.x
  split <;> simp [sub_div,div_self pos] <;> ring

lemma follows (hr : 0 < R) (a : p.i < R*R) (b : q.i < R*R) (le : Before p q)
    (far : p.site ≠ q.site → 200*R ≤ |p.site-q.site|) : Bead.Follows (bead R p) (bead R q) 0 := by
  rcases le with k|⟨e,u,h⟩
  · have r : (1:ℝ) ≤ R := by exact_mod_cast hr
    have gap := far k.ne
    rw [abs_of_neg (sub_neg.mpr k)] at gap
    left; linarith [(abs_le.mp (width hr a).1).2,(abs_le.mp (width hr b).1).1]
  unfold bead Bead.Follows
  rw [← e,← u]
  split <;> rename_i r <;> simp [r] at h ⊢
  · rcases Slot.ordered h R with v|⟨v,w⟩
    · left; linarith
    right; rw [v]; simp; linarith
  rcases Slot.ordered h R with v|⟨v,w⟩
  · left; linarith
  right; rw [v]; simpa using w

end Seat

namespace Face

variable (W : Face R S)

include W in
lemma pos : 0 < S := lt_of_lt_of_le (by have := W.positive; positivity) W.room

def Accepts (p : Seat) := p.site ∈ W.sites ∧ p.i < R*R

structure Fits (P : Fin n → Seat) : Prop where
  valid : ∀ i, W.Accepts (P i)
  order : ∀ i j, i < j → (P i).Before (P j)

lemma space {p : Seat} (h : W.Accepts p) :
    80*R ≤ (Seat.bead R p).a ∧ (Seat.bead R p).a + 80*R ≤ 8*S := by
  obtain ⟨a,b⟩ := W.ends _ h.1
  obtain ⟨c,d⟩ := abs_le.mp (Seat.width W.positive h.2).1
  constructor <;> linarith

lemma valid {p : Seat} (h : W.Accepts p) : Bead.Valid S (Seat.bead R p) := by
  have r : (1:ℝ) ≤ R := by exact_mod_cast W.positive
  obtain ⟨a,b⟩ := W.space h
  obtain ⟨u,v⟩ := Slot.height W.positive
  obtain ⟨c,d⟩ := Slot.tooth W.positive p.i
  have room := W.room
  refine ⟨by linarith,by linarith,?_⟩
  unfold Seat.bead
  split <;> dsimp only <;> refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma rows {P : Fin n → Seat} (h : W.Fits P) : Rows S (Seat.bead R ∘ P) := by
  refine ⟨fun i => W.valid (h.valid i),?_⟩
  intro i j lt
  refine ⟨Seat.follows W.positive (h.valid i).2 (h.valid j).2 (h.order i j lt)
    (W.spacing _ (h.valid i).1 _ (h.valid j).1),?_⟩
  have r : (1:ℝ) ≤ R := by exact_mod_cast W.positive
  left; dsimp only [comp_apply]; linarith [(W.space (h.valid i)).1,(W.space (h.valid j)).2]

theorem periodic_graph : ∃ g : ℝ → ℝ, Continuous g ∧ Periodic g (8*S) ∧
    (∀ x, g x ∈ Icc 0 (S/8)) ∧ EqOn g W.relief (Ico 0 (8*S)) := by
  have _ : Fact (0 < 8*S) := ⟨by have := W.pos; positivity⟩
  have close : W.relief 0 = W.relief (8*S) := by
    rw [W.flat (s := 0) fun c hc => by linarith [(W.ends _ hc).1,neg_le_abs (0-c)],
      W.flat (s := 8*S) fun c hc => by linarith [(W.ends _ hc).2,le_abs_self (8*S-c)]]
  let f := AddCircle.liftIco (8*S) 0 W.relief
  have cf : Continuous f := AddCircle.liftIco_zero_continuous close W.continuous.continuousOn
  refine ⟨fun x => f x,cf.comp (AddCircle.continuous_mk' _),?_,?_,fun _ h =>
    AddCircle.liftIco_zero_coe_apply h⟩
  · intro x; dsimp only; rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  intro x
  dsimp only
  let a := AddCircle.equivIco (8*S) 0 (x : AddCircle (8*S))
  have ha : (a.val : AddCircle (8*S)) = x := AddCircle.coe_equivIco
  have mem : a.val ∈ Ico 0 (8*S) := by simpa using a.property
  rw [← ha,show f a.val = W.relief a.val from AddCircle.liftIco_zero_coe_apply mem]
  obtain ⟨l,u⟩ := W.bound W.positive a.val
  exact ⟨l,by linarith [W.room,Nat.cast_nonneg (α := ℝ) R]⟩

lemma marked {p : Seat} (h : W.Accepts p) :
    let q := (Seat.bead R p).atTime 1
    q.1 ∈ Ico 0 (8*S) ∧ W.relief q.1 = q.2 := by
  rw [Seat.read (W.valid h)]
  obtain ⟨a,b⟩ := W.ends _ h.1
  have w := (Seat.width W.positive h.2).2
  obtain ⟨l,u⟩ := abs_lt.mp w
  refine ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,?_⟩
  dsimp
  rw [W.at_slot h.1 (by rw [add_sub_cancel_left]; linarith),add_sub_cancel_left]
  unfold Seat.offset; split <;> simp only [Slot.even,Slot.marked W.positive h.2]

end Face

#print axioms Face.rows
#print axioms Face.periodic_graph
#print axioms Face.marked

end Diao
end
