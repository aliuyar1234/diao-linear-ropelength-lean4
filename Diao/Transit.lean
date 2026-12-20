module

public import Diao.Slabs

/-!
Position the two itineraries, now including either sign and the offset.
`dock` records the frame transported through the turns. There is no
short-run exception to any of the clearance estimates.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

noncomputable section
namespace Diao

def dock (b : Box) (g : Gate) (q : ℝ × ℝ) : Space := match g with
  | none => !₂[q.2,q.1,b.z/2]
  | some i => !₂[signed i (b.x/2),q.1,-signed i q.2]

theorem dock_level (b g q) : ⟪bearing g,dock b g q⟫_ℝ = wall b g := by
  rcases g with _|i
  · rw [bearing_top]; rfl
  rw [bearing_side]; exact signed_twice _ _

variable {A : Type} [TopologicalSpace A] {S : Set A} {D G o : ℝ} {b : Box}

structure Transit (b : Box) (G o : ℝ) (g : Gate) (r : Ribbon S D) (f : Run S) : Prop where
  start : ∀ x, f.draw (x,0) = !₂[r.u x,r.y x,50*D]
  finish : ∀ x, shift o (f.draw (x,1)) = dock b g (r.point x)
  whereAt : ∀ x t, shift o (f.draw (x,t)) ∈ gutter b D o
  leaves : ∀ x t, let p := f.draw (x,t)
    |p 0| < G+1 → 50*D ≤ p 2 ∧ (p 2 < 50*D+1 → p 0 = r.u x ∧ p 1 = r.y x)
  lands : ∀ x t, let p := shift o (f.draw (x,t))
    wall b g - 1 < ⟪bearing g,p⟫_ℝ → p ∈ LineThrough (dock b g (r.point x)) (bearing g)

lemma signed_add (i : Bool) (a c : ℝ) : signed i (a+c) = signed i a + signed i c := by
  cases i <;> simp [signed,add_comm]

lemma signed_inj (i : Bool) : Function.Injective (signed i) :=
  Function.LeftInverse.injective (signed_twice i)

lemma run_mirror (f : Run S) (i : Bool) (p) :
    let g := f.move (mirrorX i)
    signed i (g.draw p 0) = f.draw p 0 ∧ g.draw p 1 = f.draw p 1 ∧ g.draw p 2 = f.draw p 2 := by
  simp only [Run.move,Function.comp_apply,mirrorX_apply]
  exact ⟨signed_twice i _,rfl,rfl⟩

lemma parallel_side {x y : Space} (s : Bool) (h : x 1 = y 1) (k : x 2 = y 2) :
    x ∈ LineThrough y (bearing (some s)) := by
  obtain ⟨t,rfl⟩ := parallel_x h k
  cases s
  · exact ⟨-t,by simp [bearing]⟩
  exact ⟨t,rfl⟩

namespace Bay

variable [CompactSpace A] (p : Bay b D G o) (r : Ribbon S D)
include p

theorem toTop : ∃ f : Run S, Transit b G o none r f := by
  obtain ⟨i,s⟩ : ∃ i, signed i o = -|o| := by
    rcases le_total o 0 with lo|hi
    · exact ⟨true,by simp [signed,abs_of_nonpos lo]⟩
    exact ⟨false,by simp [signed,abs_of_nonneg hi]⟩
  have big := p.large
  have tall := p.z
  obtain ⟨f,l,k,walk⟩ := (r.sign i).upstairs (abs_nonneg o) (b := b.z/2)
    (h := b.z/2-500*D) (by linarith) (by linarith) big
  let g := f.move (mirrorX i)
  have at_x (x t) : signed i (g.draw (x,t) 0) = f.draw (x,t) 0 := (run_mirror f i _).1
  have at_col (x t) : signed i (shift o (g.draw (x,t)) 0) = -|o| + f.draw (x,t) 0 := by
    change signed i (o+g.draw (x,t) 0) = _; rw [signed_add,s,at_x]
  have track (x t) : g.draw (x,t) 1 = r.y x ∧
      signed i (g.draw (x,t) 0) ∈ Icc (signed i (r.u x)) (|o|+signed i (r.u x)) ∧
      g.draw (x,t) 2 ∈ Icc (50*D) (b.z/2) ∧
      (g.draw (x,t) 0 = r.u x ∨ b.z/2-500*D-signed i (r.u x) ≤ g.draw (x,t) 2) ∧
      (shift o (g.draw (x,t)) 0 = r.u x ∨ g.draw (x,t) 2 ≤ b.z/2-500*D-signed i (r.u x)) := by
    obtain ⟨a,d,e,j,u⟩ := walk x t
    rw [at_x,show g.draw (x,t) 1 = f.draw (x,t) 1 from (run_mirror f i _).2.1,
      show g.draw (x,t) 2 = f.draw (x,t) 2 from (run_mirror f i _).2.2]
    refine ⟨a,d,e,j.imp (fun h => signed_inj i ((at_x x t).trans h)) id,u.imp (fun h => ?_) id⟩
    apply signed_inj i; rw [at_col,h,neg_add_cancel_left]; rfl
  refine ⟨g,⟨?_,?_,?_,?_,?_⟩⟩
  · intro x
    change mirrorX i (f.draw (x,0)) = _
    rw [l,mirrorX_apply]
    exact congrArg (fun z : ℝ => (!₂[z,r.y x,50*D] : Space)) (signed_twice i _)
  · intro x
    ext j; fin_cases j
    · change shift o (g.draw (x,1)) 0 = r.u x
      apply signed_inj i; rw [at_col,k]
      change -|o|+(|o|+signed i (r.u x)) = signed i (r.u x); ring
    · rw [shift_at]; exact (track x 1).1
    rw [shift_at]; exact (run_mirror f i (x,1)).2.2.trans (by rw [k]; rfl)
  · intro x t
    obtain ⟨y,⟨u,v⟩,⟨a,d⟩,j,_⟩ := track x t
    have w := abs_le.mp ((abs_signed i (r.u x)).trans_le (r.bound x).2)
    have e : |shift o (g.draw (x,t)) 0| ≤ b.x/2 := by
      rw [← abs_signed i,at_col,abs_le]
      rw [at_x] at u v
      constructor <;> linarith [p.off,p.wide,p.margin]
    refine ⟨⟨e,?_,?_⟩,?_⟩
    · rw [shift_at]; change |g.draw (x,t) 1| ≤ _; rw [y]; exact (r.bound _).1.trans (by linarith [p.y])
    · rw [shift_at]; exact abs_le.mpr ⟨by change _ ≤ g.draw (x,t) 2; linarith,d⟩
    rw [shift_at]
    rcases j with j|j
    · left; change |o+g.draw (x,t) 0-o| ≤ D; rw [add_sub_cancel_left,j]; exact (r.bound x).2
    exact .inr (.inl (show _ ≤ g.draw (x,t) 2 by linarith))
  · intro x t
    obtain ⟨y,_,⟨lo,_⟩,j,_⟩ := track x t
    have w := abs_le.mp ((abs_signed i (r.u x)).trans_le (r.bound x).2)
    exact fun _ => ⟨lo,fun h => ⟨j.resolve_right (by linarith),y⟩⟩
  intro x t
  obtain ⟨y,_,_,_,j⟩ := track x t
  have w := abs_le.mp ((abs_signed i (r.u x)).trans_le (r.bound x).2)
  dsimp only
  intro h
  rw [wall,bearing_top,shift_at] at h
  change b.z/2-1 < g.draw (x,t) 2 at h
  apply parallel_z (j.resolve_right (by linarith))
  rw [shift_at]; exact y

theorem toSide [T2Space A] (i : Bool) : ∃ f : Run S, Transit b G o (some i) r f := by
  have big := p.large
  have tall := p.z
  have off := abs_le.mp ((abs_signed i o).trans_le p.off)
  have len := p.margin
  have wide := p.wide
  let B := b.x/2-signed i o
  have low : 2*G ≤ B := by unfold B; linarith
  let q := r.sign i
  obtain ⟨f,l,k,walk⟩ := q.sideways (c := B-1000*D) (a := B-500*D) (b := B)
    (h := b.z/2-500*D) (by linarith) (by linarith) (by linarith) (by linarith) big
  let g := f.move (mirrorX i)
  have at_x (x t) : signed i (g.draw (x,t) 0) = f.draw (x,t) 0 := (run_mirror f i _).1
  have at_y (x t) : shift o (g.draw (x,t)) 1 = r.y x := by
    rw [shift_at]; exact (run_mirror f i (x,t)).2.1.trans (walk x t).1
  have at_z (x t) : shift o (g.draw (x,t)) 2 = f.draw (x,t) 2 := by
    rw [shift_at]; exact (run_mirror f i _).2.2
  have at_col (x t) : signed i (shift o (g.draw (x,t)) 0) = signed i o + f.draw (x,t) 0 := by
    change signed i (o+g.draw (x,t) 0) = _; rw [signed_add,at_x]
  refine ⟨g,⟨?_,?_,?_,?_,?_⟩⟩
  · intro x
    change mirrorX i (f.draw (x,0)) = _
    rw [l,mirrorX_apply]
    exact congrArg (fun z : ℝ => (!₂[z,r.y x,50*D] : Space)) (signed_twice i _)
  · intro x
    ext j; fin_cases j
    · change shift o (g.draw (x,1)) 0 = signed i (b.x/2)
      apply signed_inj i; rw [at_col,k,signed_twice]
      exact add_sub_cancel _ _
    · exact at_y x 1
    exact (at_z x 1).trans (by rw [k]; rfl)
  · intro x t
    obtain ⟨_,⟨u,v⟩,⟨a,d⟩,j,_⟩ := walk x t
    have w := abs_le.mp (q.bound x).2
    have e : |shift o (g.draw (x,t)) 0| ≤ b.x/2 := by
      rw [← abs_signed i,at_col,abs_le]
      unfold B at v; constructor <;> linarith
    refine ⟨⟨e,?_,?_⟩,?_⟩
    · rw [at_y]; exact (r.bound _).1.trans (by linarith [p.y])
    · rw [at_z,abs_le]; constructor <;> linarith
    rcases j with j|j|j
    · left; change |o+g.draw (x,t) 0-o| ≤ D
      rw [add_sub_cancel_left,← abs_signed i,at_x,j.1]; exact (q.bound _).2
    · right; left; rw [at_z]; linarith
    right; right; rw [← abs_signed i,at_col]
    unfold B at j; exact le_trans (by linarith) (le_abs_self _)
  · intro x t
    obtain ⟨y,_,_,j,_⟩ := walk x t
    have w := abs_le.mp (q.bound x).2
    dsimp only; intro e
    have le : f.draw (x,t) 0 < G+1 := (le_abs_self _).trans_lt (by rw [← at_x,abs_signed]; exact e)
    rw [show g.draw (x,t) 2 = f.draw (x,t) 2 from (run_mirror f i _).2.2]
    rcases j with j|j|j
    · exact ⟨j.2,fun _ => ⟨signed_inj i ((at_x x t).trans j.1),(run_mirror f i (x,t)).2.1.trans y⟩⟩
    · exact ⟨by linarith,fun h => by linarith⟩
    linarith
  intro x t
  have w := abs_le.mp (q.bound x).2
  dsimp only; intro h
  rw [wall,bearing_side,at_col] at h
  apply parallel_side i (at_y x t)
  rw [at_z]; exact (walk x t).2.2.2.2.resolve_left (by unfold B; linarith)

theorem transit [T2Space A] (g) : ∃ f : Run S, Transit b G o g r f := by
  rcases g with _|i
  · exact p.toTop r
  exact p.toSide r i

end Bay

#print axioms Bay.toTop
#print axioms Bay.toSide
#print axioms Bay.transit

end Diao
end
