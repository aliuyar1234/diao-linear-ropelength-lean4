module

public import Diao.Tiles
public import Diao.Layout

/-!
Position a node of the layout in Euclidean space. In parent-centered
coordinates the center of the left child uses the *right* child's
length, and conversely. In particular the two inlets need not have
opposite abscissas. The estimates include the entire closed boxes.
-/

@[expose] public section

open Set Function
open scoped Classical

noncomputable section
namespace Diao

abbrev Motion := Space ≃ᵃⁱ[ℝ] Space

def Tile.move (X : Tile) (F : Motion) : Tile where
  src := X.src
  f := F ∘ X.f
  closed := X.closed
  cont := F.continuous.comp_continuousOn X.cont
  inj := fun _ hx _ hy eq => X.inj hx hy (F.injective eq)

lemma Tile.move_target (X : Tile) (F : Motion) : (X.move F).target = F '' X.target :=
  (image_image F X.f X.src).symm

lemma Tile.move_trace (X : Tile) (F : Motion) (K : Set Space) :
    (X.move F).trace K = F '' X.trace K := (image_image F X.f (X.src ∩ K)).symm

lemma Tile.RigidSpot.move {X : Tile} (h : X.RigidSpot) (F : Motion) : (X.move F).RigidSpot := by
  obtain ⟨p,r,hr,E,sub,eq⟩ := h
  exact ⟨p,r,hr,E.trans F,sub,fun _ hx => congrArg F (eq hx)⟩

lemma Tile.trace_sub (X : Tile) (K : Set Space) : X.trace K ⊆ X.target :=
  image_mono inter_subset_left

def shift (s : ℝ) : Motion := AffineIsometryEquiv.constVAdd ℝ Space (!₂[s,0,0] : Space)

namespace Box

def region (b : Box) := {x : Space | |x 0| ≤ b.x/2 ∧ |x 1| ≤ b.y/2 ∧ |x 2| ≤ b.z/2}

variable {b c : Box}

def restore (b c : Box) : Motion :=
  if c = b then AffineIsometryEquiv.refl ℝ Space
  else if c = ⟨b.y,b.z,b.x⟩ then
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)).toAffineIsometryEquiv
  else (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3).symm).toAffineIsometryEquiv

theorem First.restore_maps (bc : b.First c) : MapsTo (restore b c) c.region b.region := by
  unfold restore
  split_ifs with h h'
  · subst c; exact fun _ hx => hx
  · subst c
    rintro x ⟨u,v,w⟩
    exact ⟨w,u,v⟩
  obtain rfl := (bc.1.resolve_left h).resolve_left h'
  rintro x ⟨u,v,w⟩
  exact ⟨v,w,u⟩

end Box

def leftShift (c : Box) (m u v : ℝ) := shift (-(c.child m v u).x/2 - trim m*c.x)
def rightShift (c : Box) (m u v : ℝ) := shift ((c.child m u v).x/2 + trim m*c.x)
def offset (c : Box) (m u v : ℝ) := ((c.child m u v).x - (c.child m v u).x)/2

variable {b c : Box} {A m u v : ℝ} {s : Counts}

structure Placed (c : Box) (m u v D : ℝ) : Prop where
  gap : 1000*D ≤ trim m*c.x
  y : 1000*D ≤ trim m*c.y
  z : 1000*D ≤ trim m*c.z
  left : ∀ x ∈ (c.child m u v).region, leftShift c m u v x ∈ c.region ∧
    leftShift c m u v x 0 ≤ offset c m u v - trim m*c.x
  right : ∀ x ∈ (c.child m v u).region, rightShift c m u v x ∈ c.region ∧
    offset c m u v + trim m*c.x ≤ rightShift c m u v x 0
  off : |offset c m u v| ≤ c.x/4

private lemma child_width (hm : 1 ≤ m) (hu : Scale m u) (hv : Scale m v)
    (ht : trim m ≤ 1/8) (hx : 0 < c.x) : c.x/8 ≤ (c.child m u v).x := by
  have pu : 0 < u := by linarith only [hm,hu.1]
  have pv : 0 < v := by linarith only [hm,hv.1]
  have low : 1/4 ≤ u/(u+v) := (le_div_iff₀ (by positivity)).mpr (by linarith [hu.1,hv.2.1])
  have le : 1/8 ≤ u/(u+v)*(1-4*trim m) := by
    linarith only [ht,mul_le_mul_of_nonneg_right low (by linarith : 0 ≤ 1-4*trim m)]
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_right le hx.le)

theorem placement (node : Node s A m b) (bc : b.First c) (hu : Scale m u) (hv : Scale m v)
    (ht : 0 < trim m) (ht' : trim m ≤ 1/8)
    (room : 1000 * gap s m ≤ trim m * min c.x (min c.y c.z)) :
    Placed c m u v (gap s m) := by
  obtain ⟨hm,_,_,fit⟩ := node
  obtain ⟨d,hd,⟨dx,_⟩,⟨dy,_⟩,⟨dz,_⟩⟩ := fit.aspect
  have pos : 0 < c.x ∧ 0 < c.y ∧ 0 < c.z := by
    rcases bc.1 with rfl|rfl|rfl
    · exact ⟨hd.trans_le dx,hd.trans_le dy,hd.trans_le dz⟩
    · exact ⟨hd.trans_le dy,hd.trans_le dz,hd.trans_le dx⟩
    exact ⟨hd.trans_le dz,hd.trans_le dx,hd.trans_le dy⟩
  obtain ⟨px,py,pz⟩ := pos
  have pu : 0 < u := by linarith only [hm,hu.1]
  have pv : 0 < v := by linarith only [hm,hv.1]
  have sum : (c.child m u v).x + (c.child m v u).x = (1-4*trim m)*c.x := by
    dsimp [Box.child]
    rw [add_comm v u]
    field_simp
  have ratio : |(c.child m u v).x - (c.child m v u).x| ≤
      ((c.child m u v).x + (c.child m v u).x)/2 := by
    dsimp [Box.child]
    rw [add_comm v u]
    have pos : 0 < (1-4*trim m)*c.x := mul_pos (by linarith) px
    have lr : u/(u+v) ≤ 3*(v/(u+v)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [hu.2.1,hv.1]) (by positivity)
    have rl : v/(u+v) ≤ 3*(u/(u+v)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [hv.2.1,hu.1]) (by positivity)
    exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_right rl pos.le],
      by linarith only [mul_le_mul_of_nonneg_right lr pos.le]⟩
  have du := child_width hm hu hv ht' px
  have dv := child_width hm hv hu ht' px
  have tx := mul_pos ht px
  have ty := mul_pos ht py
  have tz := mul_pos ht pz
  refine ⟨room.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le),
    room.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) ht.le),
    room.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) ht.le),
    ?_,?_,?_⟩
  · rintro x ⟨hx,hy,hz⟩
    dsimp [Box.child] at hy hz
    change (|-(c.child m v u).x/2 - trim m*c.x + x 0| ≤ c.x/2 ∧ |0 + x 1| ≤ c.y/2 ∧
      |0 + x 2| ≤ c.z/2) ∧ -(c.child m v u).x/2 - trim m*c.x + x 0 ≤ _
    rw [zero_add,zero_add,abs_le]
    rw [abs_le] at hx
    unfold offset
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,by linarith⟩
  · rintro x ⟨hx,hy,hz⟩
    dsimp [Box.child] at hy hz
    change (|(c.child m u v).x/2 + trim m*c.x + x 0| ≤ c.x/2 ∧ |0 + x 1| ≤ c.y/2 ∧
      |0 + x 2| ≤ c.z/2) ∧ _ ≤ (c.child m u v).x/2 + trim m*c.x + x 0
    rw [zero_add,zero_add,abs_le]
    rw [abs_le] at hx
    unfold offset
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,by linarith⟩
  rw [offset,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem Placed.apart {D : ℝ} (h : Placed c m u v D)
    {x y : Space} (hx : x ∈ (c.child m u v).region) (hy : y ∈ (c.child m v u).region) :
    2000*D ≤ dist (leftShift c m u v x) (rightShift c m u v y) := by
  refine le_trans ?_ (PiLp.dist_apply_le (leftShift c m u v x) (rightShift c m u v y) 0)
  rw [dist_comm,Real.dist_eq]
  exact le_trans (by linarith only [h.gap,(h.left _ hx).2,(h.right _ hy).2]) (le_abs_self _)

#print axioms Box.First.restore_maps
#print axioms placement
#print axioms Placed.apart

end Diao
end
