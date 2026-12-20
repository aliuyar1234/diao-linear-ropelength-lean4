module

public import Diao.Span

/-!
The cut is always normal to a longest side of the box. The requested
outside face need not be normal to that side. Four rotations about the
cut axis let us use exactly the same route for every transverse face.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

noncomputable section
namespace Diao

structure Roll where
  switch : Bool
  up : Bool

namespace Roll

variable (a : Roll) {D G o : ℝ} {b c : Box}

def box (b : Box) : Box := if a.switch then ⟨b.x,b.z,b.y⟩ else b

def move : Motion :=
  let swap : Motion := if a.switch then
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 1 2)).toAffineIsometryEquiv
    else AffineIsometryEquiv.refl _ _
  let sign (i : Fin 3) := if i = 0 then true else if i = 1 then a.up else xor a.switch a.up
  swap.trans (LinearIsometryEquiv.piLpCongrRight 2 (fun i =>
    if sign i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)).toAffineIsometryEquiv

theorem point (p : Space) : a.move p = if a.switch then
    !₂[p 0,signed a.up (p 2),signed (!a.up) (p 1)] else
    !₂[p 0,signed a.up (p 1),signed a.up (p 2)] := by
  rcases a with ⟨(_|_),(_|_)⟩ <;> ext i <;> fin_cases i <;> rfl

theorem x (p : Space) : a.move p 0 = p 0 := by rw [a.point]; split <;> rfl

theorem back (p : Space) : a.move.symm p 0 = p 0 := by
  rw [← a.x (a.move.symm p),a.move.apply_symm_apply]

theorem bay (h : Bay b D G o) : Bay (a.box b) D G o := by
  rw [box]; split
  · exact ⟨h.large,h.wide,h.margin,h.off,h.z,h.y⟩
  exact h

theorem into (b) : MapsTo a.move (a.box b).region b.region := by
  intro x hx
  rw [a.point]
  rw [box] at hx
  split_ifs at hx ⊢
  · exact ⟨hx.1,(abs_signed _ _).trans_le hx.2.2,(abs_signed _ _).trans_le hx.2.1⟩
  exact ⟨hx.1,(abs_signed _ _).trans_le hx.2.1,(abs_signed _ _).trans_le hx.2.2⟩

theorem row : MapsTo a.move.symm (insideRow b D G o) (insideRow (a.box b) D G o) := by
  intro y h
  obtain ⟨p,rfl⟩ := a.move.surjective y
  rw [a.move.symm_apply_apply,box]
  obtain ⟨l,r,h,k⟩ := h
  rw [a.x] at l r
  rw [a.point] at h k
  split_ifs at h k ⊢
  · exact ⟨l,r,(abs_signed _ _).symm.trans_le k,(abs_signed _ _).symm.trans_le h⟩
  exact ⟨l,r,(abs_signed _ _).symm.trans_le h,(abs_signed _ _).symm.trans_le k⟩

def Aims (b c : Box) (i : Bool) (g : Gate) := wall (a.box c) g = b.x/2 ∧
  ∀ x, ⟪bearing (some i),b.restore c (a.move x)⟫_ℝ = ⟪bearing g,x⟫_ℝ

theorem aim (bc : b.First c) (i : Bool) : ∃ a : Roll, ∃ g, a.Aims b c i g := by
  by_cases h : c = b
  · subst c
    refine ⟨⟨false,true⟩,some i,rfl,?_⟩
    intro x; rw [Box.restore,ite_eq_left rfl,bearing_side,bearing_side]; rfl
  by_cases k : c = ⟨b.y,b.z,b.x⟩
  · subst c
    refine ⟨⟨false,i⟩,none,rfl,?_⟩
    intro x; rw [Box.restore,ite_eq_right h,ite_eq_left rfl,bearing_side,bearing_top]
    cases i <;> exact signed_twice _ _
  obtain rfl := (bc.1.resolve_left h).resolve_left k
  refine ⟨⟨true,i⟩,none,rfl,?_⟩
  intro x; rw [Box.restore,ite_eq_right h,ite_eq_right k,bearing_side,bearing_top]
  cases i <;> exact signed_twice _ _

end Roll

#print axioms Roll.aim
#print axioms Roll.row

end Diao
end
