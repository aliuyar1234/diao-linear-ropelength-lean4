module

public import Diao.Square

/-!
Interpolating the *entire* rim between consecutive marks, including the
last and first. Use a fixed parameter circle with labels at integer
abscissas, one unit interval per gap. For an empty list use a single
unmarked interval. Neither this circle nor the coordinate between the
two sides of the collar is a metric parameter on the strands.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Belt

def gaps (n : ℕ) := max 1 n
abbrev period (n : ℕ) : ℝ := gaps n
abbrev Domain (n : ℕ) := AddCircle (period n) × unitInterval × unitInterval

variable {n : ℕ} {S d : ℝ} {p : Fin n → ℝ × ℝ}

lemma pos (n : ℕ) : 0 < period n := by
  exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n))

def interp (m : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  f 0 + ∑ i ∈ Finset.range m, (f (i+1)-f i) * min (max (x-i) 0) 1

private lemma interp_at {m j : ℕ} (hj : j ≤ m) (f : ℕ → ℝ) : interp m f j = f j := by
  unfold interp
  rw [← Finset.sum_subset (Finset.range_mono hj) (f := fun i =>
      (f (i+1)-f i) * min (max ((j:ℝ)-i) 0) 1) (by
        intro i _ hi
        have h : (j:ℝ) ≤ i := by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hi)
        rw [max_eq_right (sub_nonpos.mpr h),min_eq_left zero_le_one,mul_zero])]
  have step (i) (hi : i ∈ Finset.range j) : min (max ((j:ℝ)-i) 0) 1 = 1 := by
    have h : (i:ℝ)+1 ≤ j := by exact_mod_cast Finset.mem_range.mp hi
    exact min_eq_right (le_trans (by linarith : (1:ℝ) ≤ j-i) (le_max_left _ _))
  rw [Finset.sum_congr rfl (g := fun i => f (i+1)-f i) (fun i hi => by rw [step i hi,mul_one]),
    Finset.sum_range_sub,add_sub_cancel]

private lemma interp_strict {m : ℕ} {f : ℕ → ℝ} (inc : ∀ i < m, f i < f (i+1)) :
    StrictMonoOn (interp m f) (Icc (0:ℝ) m) := by
  intro x hx y hy lt
  apply add_lt_add_right
  apply Finset.sum_lt_sum
  · intro i hi
    exact mul_le_mul_of_nonneg_left (min_le_min_right _ (max_le_max (sub_le_sub lt.le le_rfl)
      le_rfl)) (sub_nonneg.mpr (inc _ (Finset.mem_range.mp hi)).le)
  have hi := (Nat.floor_lt hx.1).mpr (lt.trans_le hy.2)
  refine ⟨⌊x⌋₊,Finset.mem_range.mpr hi,mul_lt_mul_of_pos_left ?_ (sub_pos.mpr (inc _ hi))⟩
  have h := Nat.floor_le hx.1
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr (h.trans lt.le))]
  have sm : x-⌊x⌋₊ < 1 := by linarith [Nat.lt_floor_add_one x]
  rw [min_eq_left sm.le]
  exact lt_min (by linarith) sm

private lemma interp_cont {X : Type*} [TopologicalSpace X] (m : ℕ)
    {f : X → ℕ → ℝ} {x : X → ℝ} (hf : ∀ i, Continuous (fun t => f t i)) (hx : Continuous x) :
    Continuous (fun t => interp m (f t) (x t)) := by
  refine (hf 0).add (continuous_finsetSum _ fun i _ => ?_)
  exact ((hf (i+1)).sub (hf i)).mul (((hx.sub continuous_const).max continuous_const).min
    continuous_const)

def first (p : Fin n → ℝ × ℝ) : ℝ × ℝ := if h : 0 < n then p ⟨0,h⟩ else 0

def knot (S : ℝ) (p : Fin n → ℝ × ℝ) (i : ℕ) : ℝ × ℝ :=
  if h : i < n then p ⟨i,h⟩ else if i = 0 then 0 else ((first p).1 + 8*S,(first p).2)

private lemma knot_start (S : ℝ) (p : Fin n → ℝ × ℝ) : knot S p 0 = first p := by
  unfold knot first
  split <;> simp

private lemma knot_end (S : ℝ) (p : Fin n → ℝ × ℝ) :
    knot S p (gaps n) = ((first p).1 + 8*S,(first p).2) := by
  have hn : ¬ gaps n < n := not_lt.mpr (le_max_right 1 _)
  have hp : gaps n ≠ 0 := ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n))
  simp [knot,hn,hp]

def abscissa (S : ℝ) (p : Fin n → ℝ × ℝ) := interp (gaps n) (fun i => (knot S p i).1)
def ordinate (S : ℝ) (p : Fin n → ℝ × ℝ) := interp (gaps n) (fun i => (knot S p i).2)

theorem label (S : ℝ) (p : Fin n → ℝ × ℝ) (i : Fin n) :
    abscissa S p i.val = (p i).1 ∧ ordinate S p i.val = (p i).2 := by
  have hi : i.val ≤ gaps n := i.isLt.le.trans (le_max_right _ _)
  simp [abscissa,ordinate,interp_at hi,knot,i.isLt]

theorem seam (S : ℝ) (p : Fin n → ℝ × ℝ) :
    abscissa S p (period n) = abscissa S p 0 + 8*S ∧ ordinate S p (period n) = ordinate S p 0 := by
  have zero (f : ℕ → ℝ) : interp (gaps n) f 0 = f 0 := by simpa using interp_at (Nat.zero_le _) f
  simp [period,abscissa,ordinate,interp_at (le_refl _),zero,knot_end,knot_start]

theorem strict (hs : 0 < S) (hp : Rim S d p) :
    StrictMonoOn (abscissa S p) (Icc 0 (period n)) := by
  apply interp_strict
  intro i hi
  by_cases hn : 0 < n
  · rw [gaps,max_eq_right hn] at hi
    have a : knot S p i = p ⟨i,hi⟩ := dite_eq_left hi
    rw [a]
    by_cases h : i+1 < n
    · have b : knot S p (i+1) = p ⟨_,h⟩ := dite_eq_left h
      rw [b]
      exact sub_pos.mp (hp.gaps ⟨i,hi⟩ ⟨_,h⟩ (by exact Nat.lt_succ_self _)).1.1
    have he : i+1 = gaps n := by unfold gaps; omega
    rw [he,knot_end,first,dite_eq_left hn]
    by_cases iz : i = 0
    · subst i; dsimp; linarith
    have gap := (hp.gaps ⟨0,hn⟩ ⟨i,hi⟩ (show 0 < i from Nat.pos_of_ne_zero iz)).2.1
    dsimp; linarith
  have hi' : i = 0 := by unfold gaps at hi; omega
  subst i
  rw [knot_start,show 0+1 = gaps n by unfold gaps; omega,knot_end]
  dsimp; linarith

private lemma knot_cont {X : Type*} [TopologicalSpace X] {p : X → Fin n → ℝ × ℝ}
    (hp : ∀ i, Continuous (fun t => p t i)) (i : ℕ) : Continuous (fun t => knot S (p t) i) := by
  unfold knot first
  split_ifs <;> first | exact hp _ | exact continuous_const | fun_prop

theorem coord_cont {X : Type*} [TopologicalSpace X] {p : X → Fin n → ℝ × ℝ} {x : X → ℝ}
    (S : ℝ) (hp : ∀ i, Continuous (fun t => p t i)) (hx : Continuous x) :
    Continuous (fun t => abscissa S (p t) (x t)) ∧ Continuous (fun t => ordinate S (p t) (x t)) :=
  ⟨interp_cont _ (fun i => (knot_cont hp i).fst) hx,interp_cont _ (fun i => (knot_cont hp i).snd) hx⟩

/-- A specified end profile, expressed in the fixed parameter of the rim. -/
structure Profile (S : ℝ) (p : Fin n → ℝ × ℝ) where
  value : ℝ → ℝ
  cont : Continuous value
  bounds : ∀ x, value x ∈ Icc 0 (S/8)
  wraps : value (period n) = value 0
  agrees : ∀ i : Fin n, value i.val = (p i).2

theorem Profile.of_graph {g : ℝ → ℝ} (hg : Continuous g) (range : ∀ s, g s ∈ Icc 0 (S/8))
    (per : Periodic g (8*S)) (marks : ∀ i, g (p i).1 = (p i).2) :
    ∃ F : Profile S p, ∀ x, F.value x = g (abscissa S p x) := by
  have hc := (coord_cont S (p := fun _ : ℝ => p) (fun _ => continuous_const) continuous_id).1
  exact ⟨⟨_,hg.comp hc,fun _ => range _,by simp only [comp_apply,id_eq,(seam S p).1,per _],
    fun i => by simp only [comp_apply,id_eq,(label S p i).1,marks i]⟩,fun _ => rfl⟩

theorem identify {x y : ℝ} {k : ℤ} (hs : 0 < S) (hp : Rim S d p)
    (hx : x ∈ Ico 0 (period n)) (hy : y ∈ Ico 0 (period n))
    (e : abscissa S p x + k*(8*S) = abscissa S p y) : x = y := by
  have inc := strict hs hp
  have bounds (a : ℝ) (ha : a ∈ Ico 0 (period n)) :
      abscissa S p a ∈ Ico (abscissa S p 0) (abscissa S p 0+8*S) := by
    rw [← (seam S p).1]
    exact ⟨inc.monotoneOn ⟨le_rfl,(pos n).le⟩ (Ico_subset_Icc_self ha) ha.1,
      inc (Ico_subset_Icc_self ha) ⟨(pos n).le,le_rfl⟩ ha.2⟩
  have K : k = 0 := by
    obtain ⟨a,b⟩ := bounds x hx
    obtain ⟨c,d⟩ := bounds y hy
    rcases lt_trichotomy k 0 with h|h|h
    · have kn : (k:ℝ)+1 ≤ 0 := by exact_mod_cast Int.add_one_le_of_lt h
      linarith only [b,c,e,mul_le_mul_of_nonneg_right kn hs.le]
    · exact h
    have kp : (1:ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt h
    linarith only [a,d,e,mul_le_mul_of_nonneg_right kp hs.le]
  apply inc.injOn (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy)
  simpa [K] using e

#print axioms strict
#print axioms Profile.of_graph
#print axioms identify

end Diao.Belt
end
