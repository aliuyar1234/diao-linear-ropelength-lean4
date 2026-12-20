module

public import Diao.Perimeters
public import Diao.Addresses

/-!
Read the marked points of the planar model in slot coordinates. On the
positive side of a hole the indices within the block run backwards;
on the negative side they run forwards. At either end they run forwards.
-/

@[expose] public section

open Function
open Set hiding center

noncomputable section
namespace Diao

namespace Rack

variable {R k : ℕ} {D : ℝ} (B : Rack R k D) (P : Ledger R k)

def letter (a : P.Socket) (i : Fin (P.count a)) :=
  (B.slate P (B.hinge P a (label i) center).val).val

theorem long_letter (b : Bool) (j : Fin k) (i : Fin (P.sizes b j)) :
    B.letter P (.inl b) ((enumeration (P.sizes b)).symm (toLex ⟨j,i⟩)) =
      rail (signed b D) (B.atY j i) := by
  let l := (enumeration (P.sizes b)).symm (toLex ⟨j,i⟩)
  let p := rail (signed b D) (B.atY j i)
  have e := B.mark_eq P (.inl b) l
  have read : (B.mouth P (.inl b)).points l = (B.atY j i,D + Slot.z R i) :=
    B.entry _ (P.cap b) j i
  rw [read] at e
  have h : B.warp p = inlet D (signed b D) (B.atY j i,D+Slot.z R i) := by
    ext u; fin_cases u
    · exact Warp.fixedX B.size (show 2*L R ≤ |signed b D| by
        rw [abs_signed]; linarith [B.room,B.size,le_abs_self D]) _
    · rfl
    change Warp.up (L R) (B.roof (B.atY j i)) 0 = D+Slot.z R i-D
    rw [Warp.top B.size (by rw [abs_zero]; linarith [B.size]),zero_add,
      add_sub_cancel_left,atY,B.marked j (i.isLt.trans_le (P.cap b j))]
  change B.tuck (B.hinge P (.inl b) (label l) center).val.val = p
  rw [B.homeomorph.injective (e.trans h.symm),B.fixed (show p 2 ≤ 0 from le_rfl)]

theorem hole_letter (b : Bool) (j : {j // P.split j = true}) {i : ℕ} (hi : i < R*R)
    (l : Fin (P.count (.inr j)))
    (read : (B.mouth P (.inr j)).points l = (signed b (L R + Slot.z R i), Slot.x R i)) :
    B.letter P (.inr j) l = rail (signed b (aperture R)) (B.atY j i) := by
  let p : Space := !₂[signed b (L R),B.atY j i,100*L R]
  have e := B.mark_eq P (.inr j) l
  rw [read] at e
  have h : B.warp p = outlet (B.site j) (100*L R) (signed b (L R + Slot.z R i),Slot.x R i) := by
    ext u; fin_cases u
    · change Warp.across (L R) (B.roof (B.atY j i)) (signed b (L R)) = signed b (L R+Slot.z R i)
      rw [atY,B.marked j hi]
      cases b
      · change Warp.across _ _ (-L R) = -(L R+Slot.z R i)
        rw [Warp.left B.size (by rw [neg_add_cancel,abs_zero]; linarith [B.size])]; ring
      change Warp.across _ _ (L R) = L R+Slot.z R i
      exact Warp.right B.size (by rw [sub_self,abs_zero]; linarith [B.size]) _
    · rfl
    exact Warp.fixedZ B.size (show L R/2 ≤ |100*L R| by linarith [B.size,le_abs_self (100*L R)]) _
  change B.tuck (B.hinge P (.inr j) (label l) center).val.val = _
  rw [B.homeomorph.injective (e.trans h.symm)]
  ext u; fin_cases u
  · change B.xs.slide (drift (100*L R)) (signed b (L R)) = signed b (aperture R)
    rw [drift,max_eq_left (by linarith [B.size])]
    cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,aperture]
    · rw [B.xs.sub (mem_singleton _)]; ring
    rw [B.xs.add (mem_singleton _)]; ring
  · exact B.fixed_mark j hi _
  exact min_eq_right (by change 0 ≤ 100*L R; linarith [B.size])

end Rack

namespace Score

open Rack

variable {R : ℕ} {h : Gate → ℕ} (s : Score h R)

def rowNo {n : ℕ} (b : Bool) (i : Fin n) := if b then i.rev else i

theorem hole (l : s.Towers) (b : Bool) (i : Fin (s.P.sizes b l)) :
    s.plate.letter s.P (.inr l) (s.block l b i) =
      rail (signed b (aperture R)) (s.plate.atY l (rowNo b i)) := by
  apply s.plate.hole_letter s.P b l ((rowNo b i).isLt.trans_le (s.P.cap b l))
  obtain ⟨r,k⟩ := Window.top s.positive (s.P.capR l) (s.P.capL l)
  cases b
  · exact k i
  change Fin (s.P.right l) at i
  have e := r i.rev
  rw [Fin.rev_rev] at e
  exact e

#print axioms Rack.long_letter
#print axioms hole

end Score
end Diao
end
