module

public import Diao.Terminals
public import Diao.Assembly

/-!
Join the central assembly to the outer route and the children. A child's
placement in the box, its boundary values and its own collar are enough;
no lower bound on distances between strands in the two pieces is assumed.
-/

@[expose] public section

open Set hiding center
open Function Topology
open scoped InnerProductSpace

noncomputable section
namespace Diao

open Rack Gate

variable {D w G o δ : ℝ} {X : Type} [TopologicalSpace X] {s : Gate → Set X} {K : Set X}
  {r : ∀ g, Avenue D w g} {g : Gate} {Z Y : Tile} {U E C : Set Space}

def faceLimit (D G o : ℝ) (g : Gate) := ⟪bearing g,!₂[o,0,0]⟫_ℝ + limitAt D G g

lemma left_limit (D G o) : faceLimit D G o (some false) = -(o-G) := by
  rw [faceLimit,bearing_side,limitAt]; change -o+G = _; ring

lemma right_limit (D G o) : faceLimit D G o (some true) = o+G := by
  rw [faceLimit,bearing_side,limitAt]; rfl

lemma shift_depth (g : Gate) (o) (x : Space) :
    ⟪bearing g,shift o x⟫_ℝ = ⟪bearing g,!₂[o,0,0]⟫_ℝ + ⟪bearing g,x⟫_ℝ := inner_add_right ..

lemma shift_line {x p e : Space} (h : x ∈ LineThrough p e) (o) :
    shift o x ∈ LineThrough (shift o p) e := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t,add_assoc _ _ _⟩

def Remote (A B : Set Space) := ∀ x ∈ A, ∀ y ∈ B, 1 ≤ dist x y

/-- The only part of the outer route that can come near the central
assembly is above it. The rest can turn back down beyond a child. -/
structure Rise (G : ℝ) (a : Avenue D w none) (E U : Set Space) : Prop where
  sub : U ⊆ E
  pipes : Pipes U
  clear : ∀ x ∈ E, 50*D ≤ x 2 ∨ G+1 ≤ |x 0|
  collar : ∀ x ∈ U, |x 0| < G+1 → x 2 < 50*D+1 →
    ∃ p ∈ a.endMarks, x ∈ LineThrough p ez

theorem Rise.empty (D w G) (a : Avenue D w none) : Rise G a ∅ ∅ := by
  have hp := Pipes.family (ι := Empty) (A := fun _ => ∅) (by simp) (by simp)
  exact ⟨Subset.rfl,by simpa using hp,by simp,by simp⟩

/-- Test a child independently in its own terminal plane. `rim` says the
child reaches that plane only at points of the common source section. -/
structure Flush (Y Z : Tile) (C : Set Space) (e : Space) (h δ : ℝ) (M : Set Space) : Prop where
  beyond : ∀ y ∈ Y.target, h ≤ ⟪e,y⟫_ℝ
  rim : ∀ x ∈ Y.src, ⟪e,Y.f x⟫_ℝ = h → x ∈ Z.src
  matchUp : EqOn Y.f Z.f (Y.src ∩ Z.src)
  collar : ∀ x ∈ Y.trace C, ⟪e,x⟫_ℝ < h+2*δ → ∃ p ∈ M, x ∈ LineThrough p e

namespace Concourse

variable (c : Concourse s K r) (len : ∀ g, (r g).span = bankLength D w G g) (high : 1000*D ≤ G)

lemma wire_range : c.wire ⊆ range c.mount.sew := by
  rintro _ ⟨x,_,rfl⟩; exact mem_range_self (x,center)

include len high

theorem depth (g) (x) (h : x ∈ range c.mount.sew) : ⟪bearing g,x⟫_ℝ ≤ limitAt D G g := by
  have b := c.bounds len high x h
  cases g with
  | none => rw [bearing_top]; exact b.2.2.2
  | some i =>
    rw [bearing_side]
    exact (le_abs_self _).trans ((abs_signed i _).trans_le b.1)

theorem upwards (u : Rise G (r none) E U) : Pipes (c.wire ∪ U) := by
  let A := {x ∈ U | |x 0| < G+1}
  have seam : Seam A c.wire (r none).endMarks (fun _ => bearing none) (1/130) := by
    apply Seam.of_plane _ (bearing_unit none) (limitAt D G none) _
      (fun y hy => c.depth len high none y (c.wire_range hy))
    · exact fun p hp q hq ne => le_trans (by norm_num) ((r none).end_spacing _ hp _ hq ne)
    · rintro x ⟨hx,lo⟩ near
      rw [bearing_top,limitAt] at near
      obtain ⟨p,hp,line⟩ := u.collar _ hx lo (by linarith)
      refine ⟨p,hp,?_,line⟩
      obtain ⟨q,_,rfl⟩ := hp; exact (r none).end_depth (len _) _ _
    · exact fun _ hy near => c.last_unit len high hy (by linarith)
    rintro x ⟨hx,lo⟩
    rw [bearing_top]; exact (u.clear _ (u.sub hx)).resolve_right lo.not_ge
  refine .join c.controlled u.pipes (seam.symm.extend ?_)
  intro x hx y hy near
  refine ⟨hy,?_⟩
  have diff := PiLp.dist_apply_le x y 0
  rw [Real.dist_eq,abs_sub_comm] at diff
  linarith only [diff,near,abs_sub_abs_le_abs_sub (y 0) (x 0),(c.bounds len high x (c.wire_range hx)).1]

theorem weld_face (small : δ ≤ 1/8) (out : Rise G (r none) E U)
    (target : Z.target ⊆ shift o '' (range c.mount.sew ∪ E))
    (trace : Z.trace C = shift o '' (c.wire ∪ U))
    (far : Remote Y.target (shift o '' E))
    (child : Flush Y Z C (bearing g) (faceLimit D G o g) δ (shift o '' (r g).endMarks)) :
    Y.Fits Z ∧ Inlet (Y.trace C) (Z.trace C) (bearing g) (faceLimit D G o g) δ := by
  have depth (x) (hx : x ∈ shift o '' range c.mount.sew) : ⟪bearing g,x⟫_ℝ ≤ faceLimit D G o g := by
    obtain ⟨a,ha,rfl⟩ := hx
    rw [shift_depth,faceLimit]; exact add_le_add_right (c.depth len high g a ha) _
  have plane (p) (hp : p ∈ shift o '' (r g).endMarks) : ⟪bearing g,p⟫_ℝ = faceLimit D G o g := by
    obtain ⟨_,⟨x,_,rfl⟩,rfl⟩ := hp
    rw [shift_depth,faceLimit]; exact congrArg _ ((r g).end_depth (len g) x center)
  constructor
  · refine ⟨child.matchUp,?_⟩
    rintro y ⟨⟨x,hx,rfl⟩,hz⟩
    have m : Y.f x ∈ Y.target := mem_image_of_mem _ hx
    have z := target hz
    rw [image_union] at z
    have hit := z.resolve_right fun u => (lt_irrefl 0)
      (zero_lt_one.trans_le ((far _ m _ u).trans_eq (dist_self _)))
    exact ⟨x,⟨hx,child.rim x hx ((depth _ hit).antisymm (child.beyond _ m))⟩,rfl⟩
  rw [trace,image_union]
  refine ⟨shift o '' c.wire,shift o '' (r g).endMarks,?_,
    fun x h => depth x (image_mono c.wire_range h),?_,?_,?_⟩
  · rintro y (hy|hy)
    · exact .inl hy
    exact .inr fun x hx => le_trans (by linarith) (far _ (Y.trace_sub C hx) _ (image_mono out.sub hy))
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    rw [AffineIsometryEquiv.dist_map]
    exact le_trans (by linarith) ((r g).end_spacing p hp q hq (fun e => ne (by rw [e])))
  · intro x hx near
    obtain ⟨p,hp,h⟩ := child.collar x hx near
    exact ⟨p,hp,plane p hp,h⟩
  rintro _ ⟨y,hy,rfl⟩ near
  rw [shift_depth,faceLimit] at near
  obtain ⟨p,hp,_,line⟩ := c.last_unit len high (g := g) hy (by linarith)
  exact ⟨_,mem_image_of_mem _ hp,plane _ (mem_image_of_mem _ hp),shift_line line o⟩

end Concourse

#print axioms Concourse.upwards
#print axioms Concourse.weld_face

end Diao
end
