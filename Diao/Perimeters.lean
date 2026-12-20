module

public import Diao.Strokes

/-!
Compute the actual boundary parametrizations of the perforated cylinder.
We remove the relief, not an unspecified homeomorphism of the rim: this
also determines the direction in which an empty window is read.
-/

@[expose] public section

open Function
open Set hiding center

noncomputable section
namespace Diao.Rack

variable {R k : ℕ} {D : ℝ} (B : Rack R k D) (P : Ledger R k)

def edge : P.Socket → (ℝ × ℝ) → Space
  | .inl b => inlet D (signed b D)
  | .inr j => outlet (B.site j) (100*L R)

lemma frame_zero (a : P.Socket) (p : ℝ × ℝ) :
    B.frame P a (atLevel p 0) = B.edge P a p := by
  cases a
  · rw [side_frame,add_zero]; rfl
  rw [top_frame,add_zero]; rfl

private lemma restore (a : P.Socket) {x : ℝ} (h : x ∈ Ico 0 (8*(B.mouth P a).S)) :
    B.warp (B.edge P a (Square.place (B.mouth P a).S x 0)) =
      B.edge P a (Square.place (B.mouth P a).S x ((B.mouth P a).face.relief x+0)) := by
  have small : |(0:ℝ)| ≤ L R/32 := by rw [abs_zero]; linarith [B.size]
  cases a with
  | inl b =>
    exact B.end_warp h small (by rw [abs_signed]; linarith [B.room,B.size,le_abs_self D])
  | inr j => exact B.top_warp j h small

def outline (a : P.Socket) (x : ℝ) :=
  let W := B.mouth P a
  B.edge P a (Square.place W.S (Belt.abscissa W.S W.marks x) 0)

theorem perimeter (a : P.Socket) {x : ℝ} (hx : x ∈ Ico 0 (Belt.period (P.count a))) :
    (B.hinge P a (x : Label _) center).val.val = B.outline P a x := by
  let W := B.mouth P a
  obtain ⟨y,hy,k,eq⟩ := Square.reduce W.face.pos (Belt.abscissa W.S W.marks x)
  have read := B.hinge_eq P a (x : Label _) center
  rw [shell,show (center:ℝ) = 0 from rfl,expand_zero,frame_zero,
    W.patch_reading _ hx y hy k eq] at read
  apply B.homeomorph.injective
  change _ = B.warp (B.edge P a (Square.place W.S (Belt.abscissa W.S W.marks x) 0))
  rw [eq,Square.period W.face.pos,B.restore P a hy]
  exact read

theorem perimeter_dial (a : P.Socket) :
    ∃ d : Dial (P.count a) (8*(B.mouth P a).S),
      ∀ x ∈ Ico 0 (Belt.period (P.count a)),
        (B.slate P (B.hinge P a (x : Label _) center).val).val =
          B.tuck (B.edge P a (Square.place (B.mouth P a).S (d.f x) 0)) := by
  refine ⟨Stamp.clock (B.mouth P a) 0,fun x hx => ?_⟩
  change B.tuck (B.hinge P a (x : Label _) center).val.val = _
  rw [B.perimeter P _ hx]
  simp only [outline,Stamp.clock,sub_zero]

theorem mark_eq (a : P.Socket) (i : Fin (P.count a)) :
    B.warp (B.hinge P a (label i) center).val.val = B.edge P a ((B.mouth P a).points i) := by
  have e := B.hinge_eq P a (label i) center
  rwa [shell,show (center:ℝ) = 0 from rfl,expand_zero,frame_zero,Window.patch_mark] at e

#print axioms perimeter_dial
#print axioms mark_eq

end Diao.Rack
end
