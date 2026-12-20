module

public import Diao.Census

/-!
On the projection sphere one need not know the profiles used in space.
The required boundary maps are just x ↦ x + k and x ↦ n - 1 - k - x
on the label circle (and the identity on a bypass).
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao

open Belt (period)

variable {n : ℕ}

def phase (b : Bool) (k : Fin (n+1)) : ℝ :=
  if b then k.val else (n:ℝ)-1-k.val

def clock (b : Bool) (k : Fin (n+1)) : Label n ≃ₜ Label n where
  toFun x := (if b then x else -x) + (phase b k : Label n)
  invFun x := if b then x - (phase b k : Label n) else (phase b k : Label n) - x
  left_inv := by cases b <;> intro x <;> simp
  right_inv := by cases b <;> intro x <;> simp [sub_eq_add_neg,add_assoc]
  continuous_toFun := by cases b <;> simp <;> fun_prop
  continuous_invFun := by cases b <;> simp <;> fun_prop

namespace clock

private lemma eq {x y : ℝ} : (x : Label n) = y ↔ ∃ i : ℤ, x + i*period n = y := by
  rw [eq_comm,← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  exact exists_congr fun i => by rw [zsmul_eq_mul,eq_sub_iff_add_eq,add_comm]

lemma value (b : Bool) (k : Fin (n+1)) (x : ℝ) :
    clock b k x = ((signed b x + phase b k : ℝ) : Label n) := by
  cases b <;> simp [signed,clock]

theorem tick (b : Bool) (k : Fin (n+1)) (i : Fin n) :
    clock b k (label i) = label (Stamp.order b k i) := by
  rw [label,label,value,eq]
  have e : period n = n := by rw [period,Belt.gaps,max_eq_right (Nat.zero_le _ |>.trans_lt i.isLt)]
  rw [e]
  have rev (j : Fin n) : (j.rev.val:ℝ) = n-1-j.val := by
    rw [Fin.val_rev,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]; ring
  cases b <;> simp only [Stamp.order,signed,phase,Bool.false_eq_true,ite_false,ite_true,rev,
    Window.index] <;> split_ifs
  · refine ⟨0,?_⟩; push_cast; ring
  · refine ⟨1,?_⟩; rw [Nat.cast_sub (by omega)]; push_cast; ring
  · refine ⟨0,?_⟩; push_cast; ring
  · refine ⟨-1,?_⟩; rw [Nat.cast_sub (by omega)]; push_cast; ring

private def shift (n : ℕ) (q : ℝ) : Dial n (period n) where
  pos := Belt.pos _
  f x := x-q
  cont := continuous_id.sub continuous_const
  inc _ _ _ _ h := sub_lt_sub_right h _
  lap := by ring

theorem sense (b : Bool) (k : Fin (n+1)) :
    Sense b k ((clock b k).prodCongr (Homeomorph.refl _)) := by
  refine ⟨fun _ => rfl,fun i => Prod.ext (tick b k i) rfl,period n,shift n 0,shift n (phase b k),?_⟩
  intro x _ y _ u
  change (clock b k x,u) = ((y : Label n),u) ↔ ∃ i : ℤ, signed b (x-0) + i*period n = y-phase b k
  rw [Prod.mk.injEq,and_iff_left rfl,value,eq,sub_zero]
  exact exists_congr fun i => by rw [eq_sub_iff_add_eq,add_right_comm]

end clock

namespace Score

variable {h : Gate → ℕ} {R : ℕ} (s : Score h R)

def dial : ∀ i, Label (s.count i) ≃ₜ Label (s.count i)
  | .inl a => clock (s.forward a) (s.gapAt a)
  | .inr _ => Homeomorph.refl _

def simple : s.Reading := fun a =>
  (clock (s.forward a) (s.gapAt a)).prodCongr (Homeomorph.refl _)

theorem simple_oriented : Oriented (s := s) s.simple := fun _ => clock.sense ..

theorem simple_names (i y) : s.names s.simple i y = ⟨s.count i,s.dial i y⟩ := by
  rcases i with a|⟨l,b⟩ <;> rfl

#print axioms simple_oriented
#print axioms simple_names

end Score
end Diao
end
