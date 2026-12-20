module

public import Diao.Compass
import Mathlib.Data.Nat.Sqrt

/-!
An inherited window can pass through arbitrarily many turns without
resizing. Its intrinsic width is set by its own number of ends, including
the zero-end case. Only the pitch of a row depends on the current box.
-/

@[expose] public section

open Function
open Set hiding center

noncomputable section
namespace Diao

open Rack

variable {n R : ℕ} {S : ℝ}

theorem Window.reading_unique {W : Window n} {p q : Label n × Depth → Point}
    (a : W.Reading p) (b : W.Reading q) : p = q := by
  let _ : Fact (0 < Belt.period n) := ⟨Belt.pos n⟩
  funext ⟨x,u⟩
  let t := AddCircle.equivIco (Belt.period n) 0 x
  have ht : t.val ∈ Ico 0 (Belt.period n) := by simpa using t.property
  obtain ⟨y,hy,k,e⟩ := Square.reduce W.face.pos (Belt.abscissa W.S W.marks t)
  rw [← show (t.val : Label n) = x from AddCircle.coe_equivIco,a t ht y hy k e,b t ht y hy k e]

def Window.patch (W : Window n) :=
  (Sleeve.exists_of_size (W := W) (V := W) le_rfl le_rfl).some.exit

theorem Window.patch_reading (W : Window n) : W.Reading W.patch.map :=
  (Sleeve.exists_of_size (W := W) (V := W) le_rfl le_rfl).some.outgoing

theorem Window.patch_at (W : Window n) (u : Depth) :
    range (fun x => W.patch.map (x,u)) = W.face.sectionAt u := Sleeve.exit_section _ u

theorem Window.patch_mark (W : Window n) (i) : W.patch.map (label i,center) = W.points i := by
  simp only [patch,Sleeve.exit,ContinuousMap.coe_mk,Sleeve.leave]; rfl

theorem Sleeve.at_exit {W V : Window n} (U : Sleeve S W V) (x u) :
    U.exit.map (x,u) = V.patch.map (x,u) :=
  congrFun (Window.reading_unique U.outgoing V.patch_reading) (x,u)

theorem Sleeve.at_entry {W V : Window n} (U : Sleeve S W V) (x u) :
    U.route (x,u,0) = atLevel (W.patch.map (x,u)) 0 := by
  have h := congrFun (Window.reading_unique U.incoming W.patch_reading) (x,u)
  conv_lhs => rw [← from_level (U.route (x,u,0)),(U.size _).2]
  simp [Belt.depthAt,← h]

namespace Stamp

def dim (n : ℕ) := Nat.sqrt (n-1) + 1

lemma pos (n) : 0 < dim n := Nat.succ_pos _

lemma pop (n) : n ≤ dim n * dim n := by
  apply le_trans _ (Nat.succ_le_succ_sqrt (n-1)); omega

theorem fit (hr : 0 < R) (hn : n ≤ R*R) : L (dim n) ≤ L R := by
  have h : dim n ≤ R := Nat.sqrt_lt.mpr (by have := Nat.mul_pos hr hr; omega)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)

def face (n : ℕ) (d : Roll) (b : Bool) (start : Fin (n+1)) : Window n :=
  Window.standard (pos n) (pop n) d.index (!b) start

def plain (n : ℕ) := face n ⟨false,true⟩ true 0

def point (i : Fin n) : Point := (Slot.x (dim n) i,L (dim n) + Slot.z (dim n) i)

def order (b : Bool) (start : Fin (n+1)) (i : Fin n) :=
  let t := Window.index start i
  if b then t else t.rev

lemma order_bij (b : Bool) (start : Fin (n+1)) : Bijective (order b start) := by
  cases b
  · exact (show Bijective (Fin.rev : Fin n → Fin n) from (show Involutive Fin.rev from
      fun x => Fin.rev_rev x).bijective).comp (Window.bijective start)
  exact Window.bijective start

def origin (R : ℕ) (d : Roll) : ℝ := L R + d.index.val*(2*L R)

lemma offset (hr : 0 < R) (d : Roll) {x u : ℝ} (hx : |x| ≤ 100*R) (hu : |u| ≤ L R/8) :
    Square.place (L R) (origin R d + x) u = d.flat (x,L R+u) := by
  have p : 0 < L R := by unfold L; positivity
  have mid : L R+x ∈ Icc (L R/2) (3*L R/2) := by
    unfold L; constructor <;> linarith [neg_le_abs x,le_abs_self x,Nat.cast_nonneg (α := ℝ) R]
  rw [show origin R d + x = (L R + x) + (↑(d.index.val:ℤ):ℝ)*(2*L R) by
    unfold origin; push_cast; ring,Square.place_turn p,Square.straight p mid hu,
    add_sub_cancel_left,d.rotation]

theorem mark (d : Roll) (b : Bool) (start : Fin (n+1)) (i : Fin n) :
    (face n d b start).patch.map (label i,center) =
      d.flat (flipX b (point (order b start i))) := by
  rw [Window.patch_mark,Window.points,Window.same_position]
  have eq (j : Fin n) (a : Bool) :
      Square.place (L (dim n)) (origin (dim n) d + signed a (Slot.x (dim n) j))
        (Slot.z (dim n) j) = d.flat (flipX a (point j)) := by
    obtain ⟨lo,hi⟩ := (Slot.bounds (pos n) (j.isLt.trans_le (pop n))).2.2
    refine offset (pos n) d (by rw [abs_signed,abs_of_nonneg lo]; linarith) ?_
    obtain ⟨l,r⟩ := Slot.tooth (pos n) j
    unfold L; rw [abs_of_nonneg (by linarith : 0 ≤ Slot.z (dim n) j)]
    linarith [(Slot.height (pos n)).2]
  cases b
  · exact eq (Window.index start i).rev false
  exact eq (Window.index start i) true

theorem plain_mark (i : Fin n) : (plain n).patch.map (label i,center) = point i := by
  rw [plain,mark,order,Window.index_zero]; rfl

end Stamp

#print axioms Window.reading_unique
#print axioms Sleeve.at_entry
#print axioms Sleeve.at_exit
#print axioms Stamp.fit
#print axioms Stamp.mark

end Diao
end
