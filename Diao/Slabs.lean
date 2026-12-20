module

public import Diao.Itinerary

/-!
The outer route may return to the middle height, but only beyond the
child's outer x face. Clearance is checked against the whole child box.
All sets here are in parent-centred coordinates.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

noncomputable section
namespace Diao

variable {b : Box} {D G o m u v w : ℝ}

structure Bay (b : Box) (D G o : ℝ) : Prop where
  large : 1 ≤ D
  wide : 1000*D ≤ G
  margin : 8*G ≤ b.x
  off : |o| ≤ b.x/4
  y : 8000*D ≤ b.y
  z : 8000*D ≤ b.z

def insideRow (b : Box) (D G o : ℝ) := {p : Space |
  G ≤ |p 0-o| ∧ |p 0| ≤ b.x/2-G ∧ |p 1| ≤ b.y/2-1000*D ∧ |p 2| ≤ b.z/2-1000*D}

def gutter (b : Box) (D o : ℝ) := {p ∈ b.region |
  |p 0-o| ≤ D ∨ b.z/2-501*D ≤ p 2 ∨ b.x/2-501*D ≤ |p 0|}

def wall (b : Box) : Gate → ℝ
  | none => b.z/2
  | some _ => b.x/2

lemma shift_at (o : ℝ) (x : Space) : shift o x = !₂[o+x 0,x 1,x 2] := by
  ext i; fin_cases i; exacts [rfl,zero_add _,zero_add _]

theorem Placed.bay (p : Placed b m u v D) (large : 1 ≤ D) (ht : 0 < trim m) (ht' : trim m ≤ 1/8) :
    Bay b D (trim m*b.x) (offset b m u v) := by
  have big (x : ℝ) (lo : 1000*D ≤ trim m*x) : 0 < x ∧ 8*(trim m*x) ≤ x := by
    have pos : 0 < x := pos_of_mul_pos_right (by linarith : 0 < trim m*x) ht.le
    exact ⟨pos,by linarith [mul_le_mul_of_nonneg_right ht' pos.le]⟩
  exact ⟨large,p.gap,(big _ p.gap).2,p.off,by linarith [(big _ p.y).2,p.y],
    by linarith [(big _ p.z).2,p.z]⟩

theorem Placed.shores (p : Placed b m u v D) (hu : 0 < u) (hv : 0 < v) :
    leftShift b m u v '' (b.child m u v).region ∪ rightShift b m u v '' (b.child m v u).region ⊆
      insideRow b D (trim m*b.x) (offset b m u v) := by
  have sum : (b.child m u v).x + (b.child m v u).x = (1-4*trim m)*b.x := by
    dsimp [Box.child]; rw [add_comm v u]; field_simp
  have off := abs_le.mp p.off
  unfold offset at off
  rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · have lo := (p.left x hx).2
    refine ⟨le_trans (by linarith) (neg_le_abs _),?_⟩
    obtain ⟨h,k,l⟩ := hx
    rw [leftShift,shift_at]
    change |-(b.child m v u).x/2-trim m*b.x+x 0| ≤ _ ∧ |x 1| ≤ _ ∧ |x 2| ≤ _
    dsimp [Box.child] at k l
    rw [abs_le] at h ⊢
    exact ⟨⟨by linarith,by linarith⟩,by linarith [p.y],by linarith [p.z]⟩
  have hi := (p.right x hx).2
  refine ⟨le_trans (by linarith) (le_abs_self _),?_⟩
  obtain ⟨h,k,l⟩ := hx
  rw [rightShift,shift_at]
  change |(b.child m u v).x/2+trim m*b.x+x 0| ≤ _ ∧ |x 1| ≤ _ ∧ |x 2| ≤ _
  dsimp [Box.child] at k l
  rw [abs_le] at h ⊢
  exact ⟨⟨by linarith,by linarith⟩,by linarith [p.y],by linarith [p.z]⟩

namespace Bay

variable (bay : Bay b D G o)
include bay

theorem remote : Remote (insideRow b D G o) (gutter b D o) := by
  rintro x ⟨l,r,_,z⟩ y ⟨_,a|a|a⟩
  · apply le_trans _ (PiLp.dist_apply_le x y 0)
    rw [Real.dist_eq]
    linarith only [l,a,bay.large,bay.wide,abs_sub_abs_le_abs_sub (x 0-o) (y 0-o),
      show |x 0-o-(y 0-o)| = |x 0-y 0| by ring_nf]
  · apply le_trans _ (PiLp.dist_apply_le x y 2)
    rw [Real.dist_eq]
    linarith only [a,bay.large,z,le_abs_self (x 2),neg_le_abs (x 2-y 2)]
  apply le_trans _ (PiLp.dist_apply_le x y 0)
  rw [Real.dist_eq,abs_sub_comm]
  linarith only [a,r,bay.large,bay.wide,abs_sub_abs_le_abs_sub (y 0) (x 0)]

theorem inner {p} (h : p ∈ insideRow b D G o) (g) : ⟪bearing g,p⟫_ℝ ≤ wall b g - 1 := by
  cases g with
  | none => rw [bearing_top,wall]; linarith [h.2.2.2,bay.large,le_abs_self (p 2)]
  | some s =>
    rw [bearing_side,wall]
    linarith [h.2.1,bay.large,bay.wide,le_abs_self (signed s (p 0)),abs_signed s (p 0)]

theorem middle {X : Type} [TopologicalSpace X] {s : Gate → Set X} {K : Set X}
    {r : ∀ g, Avenue D w g} (c : Concourse s K r)
    (len : ∀ g, (r g).span = bankLength D w G g) {p} (hp : p ∈ range c.mount.sew) :
    shift o p ∈ b.region ∧ ∀ g, ⟪bearing g,shift o p⟫_ℝ ≤ wall b g - 1 := by
  obtain ⟨x,y,l,h⟩ := c.bounds len bay.wide p hp
  have x' : |o+p 0| ≤ b.x/2-1 := (abs_add_le _ _).trans (by
    linarith [bay.large,bay.off,bay.wide,bay.margin])
  have z : |p 2| ≤ b.z/2-1 := abs_le.mpr ⟨by linarith [bay.large,bay.z],by linarith [bay.large,bay.z]⟩
  rw [shift_at]
  refine ⟨⟨x'.trans (by linarith),y.trans (by linarith [bay.large,bay.y]),z.trans (by linarith)⟩,?_⟩
  rintro (_|i)
  · rw [bearing_top]; exact (le_abs_self _).trans z
  rw [bearing_side]; exact (le_abs_self _).trans ((abs_signed _ _).trans_le x')

end Bay

#print axioms Placed.shores
#print axioms Bay.remote
#print axioms Bay.middle

end Diao
end
