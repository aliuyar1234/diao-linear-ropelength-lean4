module

public import Diao.Sections

/-!
The folded connector and the converter agree at every depth sufficiently
near the marked level. On each profile the cutoff of the warp is constant
on the whole support of the teeth. Elsewhere both models are flat.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Rack

variable {R k : ℕ} {D s u x : ℝ} (B : Rack R k D)

def inlet (D x : ℝ) (q : ℝ × ℝ) : Space := !₂[x,q.1,q.2-D]
def outlet (y z : ℝ) (q : ℝ × ℝ) : Space := !₂[q.1,y+q.2,z]

private lemma roof_zero {y : ℝ} (h : D/4 ≤ |y|) : B.roof y = 0 := by
  apply Bank.flat
  intro c hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  have p := B.room
  unfold L at p
  rw [zero_add]
  linarith only [abs_sub_abs_le_abs_sub y (B.site i),B.width i,h,p,Nat.cast_nonneg (α := ℝ) R]

lemma end_warp (hs : s ∈ Ico 0 (8*D)) (hu : |u| ≤ L R/32) (hx : 2*L R ≤ |x|) :
    B.warp (inlet D x (Square.place D s u)) =
      inlet D x (Square.place D s (B.endFace.relief s+u)) := by
  have hd := B.endFace.pos
  have small : |u| ≤ D/8 := by linarith [B.room,B.size]
  have h : B.endFace.relief s = B.roof (s-D) := by rw [← B.at_end,add_sub_cancel]
  by_cases center : |s-D| ≤ D/2
  · have loc : s ∈ Icc (D/2) (3*D/2) := by
      rw [abs_le] at center; constructor <;> linarith [center.1,center.2]
    obtain ⟨a,b⟩ := B.small (s-D)
    have hi : |B.roof (s-D)+u| ≤ D/8 := by
      rw [abs_le]; constructor <;> linarith [B.room,(abs_le.mp hu).1,(abs_le.mp hu).2]
    rw [h,Square.straight hd loc small,Square.straight hd loc hi]
    ext i; fin_cases i
    · exact Warp.fixedX B.size hx _
    · rfl
    change Warp.up (L R) (B.roof (s-D)) (D+u-D) = D+(_+u)-D
    rw [add_sub_cancel_left,add_sub_cancel_left,Warp.top B.size (by linarith [B.size]),add_comm]
  rw [h,B.roof_zero (by linarith),zero_add]
  let q := Square.place D s u
  have hz : Warp.up (L R) (B.roof q.1) (q.2-D) = q.2-D := by
    by_cases high : L R/2 ≤ |q.2-D|
    · exact Warp.fixedZ B.size high _
    by_cases wide : D/4 ≤ |q.1|
    · rw [B.roof_zero wide,Warp.up,zero_mul,add_zero]
    have eq : ‖q‖ = D+u := Square.radius hd (by linarith : |u| ≤ D/4) s
    have z : 0 ≤ q.2 := by linarith [B.room,neg_le_abs (q.2-D)]
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg z,
      max_eq_right (by linarith [B.room,neg_le_abs (q.2-D)])] at eq
    have l : D+q.1 ∈ Icc (D/2) (3*D/2) := by constructor <;> linarith [neg_le_abs q.1,le_abs_self q.1]
    have a : s = D+q.1 := by
      apply Square.unique hd (by linarith : |u| ≤ D/4) hs ⟨by linarith [l.1],by linarith [l.2]⟩
      rw [Square.straight hd l small,add_sub_cancel_left,← eq]
    exact (center (by rw [a,add_sub_cancel_left]; linarith)).elim
  ext i; fin_cases i
  · exact Warp.fixedX B.size hx _
  · rfl
  exact hz

include B in
private lemma rside {y : ℝ} (hy : |y| ≤ L R/2) (hu : |u| ≤ L R/8) :
    Square.place (L R) (3*L R-y) u = (L R+u,y) := by
  have h := B.size
  have loc : L R-y ∈ Icc (L R/2) (3*L R/2) := by
    rw [abs_le] at hy; constructor <;> linarith [hy.1,hy.2]
  rw [show 3*L R-y = L R-y+↑(1:ℤ)*(2*L R) by push_cast; ring,
    Square.place_turn h,Square.straight h loc hu]
  simp [Square.turn]

include B in
private lemma lside {y : ℝ} (hy : |y| ≤ L R/2) (hu : |u| ≤ L R/8) :
    Square.place (L R) (7*L R+y) u = (-(L R+u),y) := by
  have h := B.size
  have loc : L R+y ∈ Icc (L R/2) (3*L R/2) := by
    rw [abs_le] at hy; constructor <;> linarith [hy.1,hy.2]
  rw [show 7*L R+y = L R+y+↑(3:ℤ)*(2*L R) by push_cast; ring,
    Square.place_turn h,Square.straight h loc hu]
  norm_num [Square.turn,pow_succ,IsometryEquiv.mul_apply]

lemma top_warp (j : Fin k) (hs : s ∈ Ico 0 (8*L R)) (hu : |u| ≤ L R/32) :
    B.warp (outlet (B.site j) (100*L R) (Square.place (L R) s u)) =
      outlet (B.site j) (100*L R)
        (Square.place (L R) s ((Window.opposite B.positive).relief s+u)) := by
  let W := Window.opposite B.positive
  have ha := B.size
  have small : |u| ≤ L R/8 := by linarith
  have hi : |W.relief s+u| ≤ L R/8 := by
    obtain ⟨a,b⟩ := W.bound B.positive s
    rw [abs_le] at hu ⊢
    unfold L at *; constructor <;> linarith [hu.1,hu.2]
  by_cases right : |s-3*L R| ≤ 100*R
  · have e : W.relief s = B.roof (B.site j+(3*L R-s)) := by
      rw [W.at_slot (by simp [W,Window.opposite]) right,
        B.at_slot j (by rw [abs_sub_comm]; unfold L at *; linarith),← Slot.even,neg_sub]
    have h : |3*L R-s| ≤ L R/2 := by rw [abs_sub_comm]; unfold L at *; linarith
    have f : 3*L R-(3*L R-s) = s := by ring
    have a := B.rside h small
    have b := B.rside h hi
    rw [f] at a b
    rw [a,b,e]
    ext i; fin_cases i
    · change Warp.across (L R) (B.roof (B.site j+(3*L R-s))) (L R+u) = L R+(_+u)
      rw [Warp.right B.size (by rw [add_sub_cancel_left]; linarith),add_right_comm,add_assoc]
    · rfl
    exact B.staysH _
  by_cases left : |s-7*L R| ≤ 100*R
  · have e : W.relief s = B.roof (B.site j+(s-7*L R)) := by
      rw [W.at_slot (by simp [W,Window.opposite]) left,B.at_slot j (by unfold L at *; linarith)]
    have h : |s-7*L R| ≤ L R/2 := by unfold L at *; linarith
    have f : 7*L R+(s-7*L R) = s := by ring
    have a := B.lside h small
    have b := B.lside h hi
    rw [f] at a b
    rw [a,b,e]
    ext i; fin_cases i
    · change Warp.across (L R) (B.roof (B.site j+(s-7*L R))) (-(L R+u)) = -(L R+(_+u))
      rw [Warp.left B.size (by rw [show -(L R+u)+L R = -u by ring,abs_neg]; linarith)]
      ring
    · rfl
    exact B.staysH _
  have f : W.relief s = 0 := by
    apply W.flat
    intro c hc
    simp only [W,Window.opposite,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl <;> linarith
  let q := Square.place (L R) s u
  have t : |u| ≤ L R/4 := by linarith
  have eq : ‖q‖ = L R+u := Square.radius ha t s
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at eq
  have bound := ((le_max_right _ _).trans_eq eq : |q.2| ≤ L R+u)
  have far : 100*R ≤ |q.2| := by
    by_contra lt
    have close : |q.2| ≤ L R/2 := by unfold L at *; linarith
    have a : |q.1| = L R+u := (max_eq_iff.mp eq).resolve_right (by
      rintro ⟨h,_⟩; linarith [(abs_le.mp hu).1]) |>.1
    rcases le_total 0 q.1 with l|l
    · rw [abs_of_nonneg l] at a
      have h : s = 3*L R-q.2 := by
        apply Square.unique ha t hs ⟨by linarith [le_abs_self q.2],by linarith [neg_le_abs q.2]⟩
        rw [B.rside close small,← a]
      exact right (by rw [h,sub_right_comm,sub_self,zero_sub,abs_neg]; linarith)
    rw [abs_of_nonpos l] at a
    have h : s = 7*L R+q.2 := by
      apply Square.unique ha t hs ⟨by linarith [neg_le_abs q.2],by linarith [le_abs_self q.2]⟩
      rw [B.lside close small,← a,neg_neg]
    exact left (by rw [h,add_sub_cancel_left]; linarith)
  have off : B.roof (B.site j+q.2) = 0 := by
    rw [B.at_slot j (by linarith [(abs_le.mp hu).2]),Slot.off far]
  rw [f,zero_add]
  ext i; fin_cases i
  · change Warp.across (L R) (B.roof (B.site j+q.2)) q.1 = q.1
    rw [Warp.across,off,zero_mul,add_zero]
  · rfl
  exact B.staysH _

#print axioms end_warp
#print axioms top_warp

end Diao.Rack
end
