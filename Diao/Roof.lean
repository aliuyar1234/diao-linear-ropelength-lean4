module

public import Diao.Arms

/-!
Realize the whole table of ordinary and split intervals in one motion.
The order of the slots is arbitrary. In an ordinary interval the two
lists must match; neither incidence nor cardinality is constrained in
a split interval, except for the capacity of the individual sides.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

theorem Pipes.family {ι : Type*} [Finite ι] {A : ι → Set Space} (p : ∀ i, Pipes (A i))
    (d : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, 2*(1/130) ≤ dist x y) : Pipes (⋃ i, A i) := by
  rw [← biUnion_univ]
  induction univ, finite_univ (α := ι) using Set.Finite.induction_on with
  | empty =>
    have e : Pipes (prism ∅ (fun _ (_ : Fin 0) => 0)) :=
      .straight (by simp) (by simp)
    simpa [prism] using e
  | @insert i s hi _ ih =>
    rw [biUnion_insert]
    refine .join (p i) ih (.far ?_)
    intro x hx y hy
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hy
    exact d i j (fun e => hi (e ▸ hj)) x hx y h

structure Ledger (R k : ℕ) where
  split : Fin k → Bool
  left : Fin k → ℕ
  right : Fin k → ℕ
  matchOrd : ∀ j, split j = false → left j = right j
  capL : ∀ j, left j ≤ R*R
  capR : ∀ j, right j ≤ R*R

namespace Rack

variable {R k n : ℕ} {D : ℝ} (B : Rack R k D) (P : Ledger R k)

def atY (j : Fin k) (i : ℕ) := B.site j + Slot.x R i

def bars (j : Fin k) (n : ℕ) := ⋃ i : Fin n, bar D (B.atY j i) 0

def bends (j : Fin k) (n : ℕ) := ⋃ i : Fin n, elbow (L R) D (100*L R) (B.atY j i) 0

def flat (j : Fin k) := if P.split j then
  reflectX '' B.bends j (P.left j) ∪ B.bends j (P.right j) else B.bars j (P.left j)

def skeleton := ⋃ j, B.flat P j

lemma tooth {i : ℕ} (j : Fin k) (hi : i < R*R) : |B.atY j i-B.site j| < L R := by
  obtain ⟨a,b⟩ := (Slot.bounds B.positive hi).2.2
  rw [atY,add_sub_cancel_left,abs_of_nonneg a]
  unfold L; linarith

lemma spaced (j : Fin k) {i l : ℕ} (ne : i ≠ l) :
    1/2 ≤ dist (B.atY j i,Slot.z R i) (B.atY j l,Slot.z R l) := by
  rw [Prod.dist_eq,atY,atY,dist_add_left]
  exact le_trans (by norm_num : (1:ℝ)/2 ≤ 4) (Slot.separated B.positive ne)

lemma bars_pipes (j : Fin k) (h : n ≤ R*R) : Pipes (B.warp '' B.bars j n) := by
  let g (i : Fin n) := (B.atY j i,Slot.z R i)
  have e : B.warp '' B.bars j n = alongX '' prism (Icc (-D) D) (fun _ => g) := by
    rw [bars,prism,image_iUnion,image_iUnion]
    apply iUnion_congr
    intro i
    rw [B.bar_image,show B.roof (B.atY j i) = Slot.z R i from B.marked j (i.isLt.trans_le h),bar_eq]
  rw [e]
  exact .rigid _ (.straight (by intros; rw [dist_self]; positivity)
    (fun _ _ _ _ ne => B.spaced j (Fin.val_ne_of_ne ne)))

lemma bends_pipes (j : Fin k) (h : n ≤ R*R) : Pipes (B.warp '' B.bends j n) := by
  let g (i : Fin n) := (B.atY j i,Slot.z R i)
  let T (i : Fin n) := Icc (L R+Slot.z R i-D) (100*L R-Slot.z R i)
  have e : B.warp '' B.bends j n = shift (L R) '' (⋃ i, bend (g i) '' T i) := by
    rw [bends,image_iUnion,image_iUnion]
    apply iUnion_congr
    intro i
    have lt := (B.small (B.atY j i)).2
    have mark : B.roof (B.atY j i) = Slot.z R i := B.marked j (i.isLt.trans_le h)
    rw [mark] at lt
    have a : L R+Slot.z R i ≤ D := by linarith [B.room,B.size]
    have b : Slot.z R i ≤ 100*L R := by linarith [B.size]
    rw [B.elbow_image,mark,elbow_eq a b]
  rw [e]
  exact .rigid _ (.bent T (fun _ _ ne => B.spaced j (Fin.val_ne_of_ne ne)))

lemma right_side (j : Fin k) (n : ℕ) (p : Space) (hp : p ∈ B.warp '' B.bends j n) : L R ≤ p 0 := by
  rw [bends,image_iUnion] at hp
  obtain ⟨i,h⟩ := mem_iUnion.mp hp
  rw [B.elbow_image] at h
  have lo := (B.small (B.atY j i)).1
  exact (le_add_of_nonneg_right lo).trans (h.2.2.2.elim (fun e => e.1.ge) And.right)

lemma flat_pipes (j : Fin k) : Pipes (B.warp '' B.flat P j) := by
  unfold flat
  split
  · rw [image_union,image_comm B.mirror]
    refine .join (.rigid _ (B.bends_pipes _ (P.capL j))) (B.bends_pipes _ (P.capR j)) (.far ?_)
    rintro _ ⟨x,hx,rfl⟩ y hy
    refine le_trans ?_ (PiLp.dist_apply_le (reflectX x) y 0)
    change 2*(1/130) ≤ dist (-(x 0)) (y 0)
    rw [Real.dist_eq]
    exact le_trans (by linarith [B.right_side _ _ _ hx,B.right_side _ _ _ hy,B.scale.1]) (neg_le_abs _)
  exact B.bars_pipes j (P.capL j)

lemma strip (j : Fin k) {p : Space} (h : p ∈ B.flat P j) : |p 1 - B.site j| < L R := by
  have at_mark {q : Space} {n : ℕ} (hn : n ≤ R*R) (hq : q ∈ B.bends j n) :
      |q 1 - B.site j| < L R := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    rw [hi.1]; exact B.tooth j (i.isLt.trans_le hn)
  unfold flat at h
  split at h
  · rcases h with ⟨x,hx,rfl⟩|h
    · exact at_mark (q := x) (P.capL j) hx
    exact at_mark (P.capR j) h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  rw [hi.1]; exact B.tooth j (i.isLt.trans_le (P.capL j))

/-- A protected region of the roof for every number of slots. -/
theorem pipes : Pipes (B.warp '' B.skeleton P) := by
  rw [skeleton,image_iUnion]
  refine .family (B.flat_pipes P) ?_
  rintro i j ne _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  refine le_trans ?_ (PiLp.dist_apply_le (B.warp x) (B.warp y) 1)
  change 2*(1/130) ≤ dist (x 1) (y 1)
  have a := B.strip P i hx
  have b := B.strip P j hy
  rw [← Real.dist_eq] at a b
  have f := B.far ne
  rw [← Real.dist_eq] at f
  linarith only [dist_triangle4 (B.site i) (x 1) (y 1) (B.site j),dist_comm (B.site i) (x 1),a,b,f,B.scale.1]

end Rack

#print axioms Pipes.family
#print axioms Rack.pipes

end Diao
end
