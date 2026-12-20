module

public import Diao.Register

/-!
Keep the two-dimensional coordinates on a window separate from those
on its supporting box face. In `dock` coordinates the four allowed changes
of frame are rotations. One reflection is needed at the left end of the
hub and one on each tower, because the raw readings use different senses.
-/

@[expose] public section

open Function Set
open scoped InnerProductSpace

noncomputable section
namespace Diao

abbrev Point := ℝ × ℝ

def mirrorY (b : Bool) (p : Point) := (p.1,signed b p.2)
def flipX (b : Bool) (p : Point) := (signed b p.1,p.2)

lemma mirrorY_twice (b p) : mirrorY b (mirrorY b p) = p := Prod.ext rfl (signed_twice b _)
lemma flipX_twice (b p) : flipX b (flipX b p) = p := Prod.ext (signed_twice b _) rfl

lemma mirrorY_add (b p q) : mirrorY b (p+q) = mirrorY b p + mirrorY b q :=
  Prod.ext rfl (signed_add b _ _)

lemma mirrorY_dist (b : Bool) (p q : Point) : dist (mirrorY b p) (mirrorY b q) = dist p q := by
  cases b <;> simp [mirrorY,signed,Prod.dist_eq]

namespace Roll

variable (a d : Roll) {b c : Box} {i : Bool} {g : Gate}

def flat (p : Point) : Point := if a.switch then (signed a.up p.2,signed (!a.up) p.1)
  else (signed a.up p.1,signed a.up p.2)

def rev : Roll := ⟨a.switch,xor a.switch a.up⟩

def after : Roll := ⟨xor a.switch d.switch,xor (a.switch && d.switch) (!(xor a.up d.up))⟩

def clockwise : Roll := ⟨true,true⟩

lemma in_space (x : ℝ) (p : Point) : a.move !₂[x,p.1,p.2] = !₂[x,(a.flat p).1,(a.flat p).2] := by
  rw [point,flat]; split <;> rfl

lemma flat_add (p q : Point) : a.flat (p+q) = a.flat p + a.flat q := by
  rw [flat,flat,flat]; split <;> simp [signed_add]

lemma flat_dist (p q : Point) : dist (a.flat p) (a.flat q) = dist p q := by
  rcases a with ⟨(_|_),(_|_)⟩ <;> simp [flat,signed,Prod.dist_eq,max_comm]

lemma flat_norm (p : Point) : ‖a.flat p‖ = ‖p‖ := by
  rw [flat]; split <;> simp [Prod.norm_def,abs_signed,max_comm]

@[fun_prop] theorem continuous_flat : Continuous a.flat := by
  unfold flat signed; split_ifs <;> fun_prop

lemma rev_flat (p : Point) : a.rev.flat (a.flat p) = p := by
  rcases a with ⟨(_|_),(_|_)⟩ <;> simp [flat,rev,signed]

lemma flat_rev (p : Point) : a.flat (a.rev.flat p) = p := by
  rcases a with ⟨(_|_),(_|_)⟩ <;> simp [flat,rev,signed]

lemma after_flat (p) : (a.after d).flat p = a.flat (d.flat p) := by
  rcases a with ⟨(_|_),(_|_)⟩ <;> rcases d with ⟨(_|_),(_|_)⟩ <;> simp [after,flat,signed]

lemma flat_inj : Injective a.flat := LeftInverse.injective a.rev_flat

def index : Fin 4 := if a.switch then (if a.up then 1 else 3) else (if a.up then 0 else 2)

lemma rotation (p) : (Square.turn ^ (a.index.val:ℤ)) p = a.flat p := by
  rcases a with ⟨(_|_),(_|_)⟩ <;>
    norm_num [index,Square.turn,pow_succ,IsometryEquiv.mul_apply,flat,signed]

lemma swap (p : Point) : p.swap = clockwise.flat (flipX false p) := by
  simp [clockwise,flipX,flat,signed,Prod.swap]

/-- In the child's coordinates the side `i` of the join faces `!i`.
The opposite normal changes how we read the second transverse coordinate. -/
def intoChild (i : Bool) (p : Point) := mirrorY i (a.flat p)

lemma intoChild_add (i p q) : a.intoChild i (p+q) = a.intoChild i p + a.intoChild i q := by
  rw [intoChild,flat_add,mirrorY_add]; rfl

def pass (i : Bool) : Roll := if i then a else a.rev

lemma pass_flat (i p) : (a.pass i).flat p = a.intoChild i (mirrorY i p) := by
  rcases a with ⟨(_|_),(_|_)⟩ <;> cases i <;> simp [pass,intoChild,flat,rev,mirrorY,signed]

def cap (i : Bool) := (a.pass i).after ⟨false,i⟩

lemma cap_flat (i p) : (a.cap i).flat p = a.intoChild i (flipX i p) := by
  rw [cap,after_flat,pass_flat]
  cases i <;> simp [flat,mirrorY,flipX,signed]

structure Lands (b c : Box) (i : Bool) (g : Gate) (d : Roll) : Prop where
  faces : a.Aims b c i g
  points : ∀ p, b.restore c (a.move (dock (a.box c) g p)) = dock b (some i) (d.flat p)

/-- Up to a transverse quarter turn, a canonical x-face can always be
requested, whichever of the three axes is longest. -/
theorem orient (bc : b.First c) (i : Bool) : ∃ a : Roll, ∃ g d, a.Lands b c i g d := by
  by_cases h : c = b
  · subst c
    refine ⟨⟨false,true⟩,some i,⟨false,true⟩,⟨rfl,?_⟩,?_⟩
    · intro x; rw [Box.restore,ite_eq_left rfl]; rfl
    intro p; rw [Box.restore,ite_eq_left rfl]; ext j; fin_cases j <;> rfl
  by_cases k : c = ⟨b.y,b.z,b.x⟩
  · subst c
    refine ⟨⟨false,i⟩,none,clockwise,⟨rfl,?_⟩,?_⟩
    · intro x; rw [Box.restore,ite_eq_right h,ite_eq_left rfl,bearing_side,bearing_top]
      cases i <;> exact signed_twice _ _
    intro p; rw [Box.restore,ite_eq_right h,ite_eq_left rfl]
    cases i <;> ext j <;> fin_cases j <;> first | rfl | exact (neg_neg _).symm
  obtain rfl := (bc.1.resolve_left h).resolve_left k
  refine ⟨⟨true,i⟩,none,⟨false,!i⟩,⟨rfl,?_⟩,?_⟩
  · intro x; rw [Box.restore,ite_eq_right h,ite_eq_right k,bearing_side,bearing_top]
    cases i <;> exact signed_twice _ _
  intro p; rw [Box.restore,ite_eq_right h,ite_eq_right k]
  cases i <;> ext j <;> fin_cases j <;> first | rfl | exact (neg_neg _).symm

end Roll

#print axioms Roll.orient
#print axioms Roll.rotation
#print axioms Roll.pass_flat
#print axioms Roll.cap_flat

end Diao
end
