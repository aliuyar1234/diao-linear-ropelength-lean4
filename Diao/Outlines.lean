module

public import Diao.Regrid

/-!
Recognize the boundary circles in the coordinates of the flat sheet.
The test for a hole involves its own slot, even when both lists are empty.
-/

@[expose] public section

open Function
open Set hiding center

noncomputable section
namespace Diao.Rack

variable {R S k : ℕ} {D d : ℝ} (B : Rack R k D) (P : Ledger R k)

def boundary : P.Socket → Set Space
  | .inl b => {p | p 0 = signed b D}
  | .inr j => {p | p 2 = 0 ∧ B.footDist j p = aperture R}

theorem seat_iff (a : P.Socket) (x : B.skin P 0) :
    (B.slate P x).val ∈ B.boundary P a ↔ x.val ∈ B.seat P a := by
  let p := x.val
  change B.tuck p ∈ _ ↔ p ∈ _
  rcases x.property with deck|wall
  · have lo : p 2 ≤ 0 := B.flat_top P deck
    rw [B.fixed lo]
    cases a with
    | inl b => exact Iff.rfl
    | inr j =>
      change p 2 = 0 ∧ B.footDist j p = aperture R ↔ p 2 = 100*L R ∧ _
      constructor
      · rintro ⟨z,h⟩; unfold aperture at h
        linarith [B.size,show L R+0 ≤ B.footDist j p from deck.2.2 z j j.property]
      rintro ⟨e,_⟩; linarith [B.size]
  have m : p ∈ B.wall P 0 := wall
  obtain ⟨z,l,_,hit,y⟩ := B.tuck_hit P m
  have small : B.footDist l (B.tuck p) ≤ 2*L R := by linarith [m.1,B.size]
  cases a with
  | inl b =>
    change B.tuck p 0 = signed b D ↔ p 0 = signed b D
    constructor <;> intro e <;> apply False.elim
    · have r := B.x_le l (B.tuck p); rw [e,abs_signed] at r
      linarith [B.room,B.size,le_abs_self D]
    have r := B.x_le l p; rw [e,abs_signed] at r
    linarith [B.room,B.size,le_abs_self D]
  | inr j =>
    change B.tuck p 2 = 0 ∧ B.footDist j (B.tuck p) = aperture R ↔
      p 2 = 100*L R ∧ |p 1-B.site j| ≤ 2*L R
    rw [and_iff_right z,aperture]
    constructor
    · intro r
      have eq := B.distinct small (i := l) (j := j) (by linarith [B.size])
      rw [eq] at hit y
      exact ⟨by linarith,by linarith [B.size,B.y_le j p]⟩
    rintro ⟨h,u⟩
    have eq : l = j.val := by
      by_contra ne
      linarith [B.far ne,B.y_le l p,B.size,abs_sub_comm (p 1) (B.site l),
        abs_sub_le (B.site l) (p 1) (B.site j)]
    rw [eq] at y; linarith

def ringAt (a : P.Socket) (x : Label (P.count a)) := (B.hinge P a x center).val

theorem ring_iff (a : P.Socket) (p : B.skin P 0) :
    p ∈ range (B.ringAt P a) ↔ (B.slate P p).val ∈ B.boundary P a := by
  rw [B.seat_iff]
  constructor
  · rintro ⟨x,rfl⟩; exact (B.hinge P a x center).property
  intro hp
  let x : B.Foot P a := ⟨p,hp⟩
  let y := (B.reference P).read a x center
  have eq : B.hinge P a y center = x :=
    ((B.reference P).bijective_read a center).1 (B.hinge_read P a y center)
  exact ⟨y,congrArg Subtype.val eq⟩

namespace Respace

variable {B} {C : Rack S k d} (e : B.Respace C) (cap : ∀ b j, P.sizes b j ≤ S*S)

theorem rings (a) : range (e.skins P cap ∘ B.ringAt P a) =
    range (C.ringAt (P.regrid cap) a) := by
  ext q
  obtain ⟨p,rfl⟩ := (e.skins P cap).surjective q
  rw [range_comp,(e.skins P cap).injective.mem_set_image,B.ring_iff]
  erw [C.ring_iff (P.regrid cap) a,e.square]
  cases a with
  | inl b => exact (e.end_eq b _).symm
  | inr j =>
    change _ = 0 ∧ B.footDist j _ = aperture R ↔ e.grow _ 2 = 0 ∧ C.footDist j (e.grow _) = aperture S
    rw [e.zero,le_antisymm_iff (a := C.footDist j _),(e.hole_iff _ j).1,(e.hole_iff _ j).2,
      ← le_antisymm_iff]

#print axioms rings

end Respace
end Diao.Rack
end
