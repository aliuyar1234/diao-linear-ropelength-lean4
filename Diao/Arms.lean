module

public import Diao.Warp

/-!
Exact images of the two kinds of track on the roof. The flat model has
level zero, walls at ±L and perpendicular arms. Warping a whole flat
arm gives a miter, including both end marks and the bend point.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao

def bar (D y u : ℝ) := {p : Space | p 1 = y ∧ -D ≤ p 0 ∧ p 0 ≤ D ∧ p 2 = u}

def elbow (a D H y u : ℝ) := {p : Space | p 1 = y ∧ p 0 ≤ D ∧ p 2 ≤ H ∧
  (p 0 = a+u ∧ u ≤ p 2 ∨ p 2 = u ∧ a+u ≤ p 0)}

def reflectX : Motion := (LinearIsometryEquiv.piLpCongrRight 2
  (fun i : Fin 3 => if i = 0 then LinearIsometryEquiv.neg ℝ else
    LinearIsometryEquiv.refl ℝ ℝ)).toAffineIsometryEquiv

def alongX : Motion := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)).toAffineIsometryEquiv

theorem bar_eq (D y u : ℝ) : bar D y u =
    alongX '' ((fun t => atLevel (y,u) t) '' Icc (-D) D) := by
  rw [image_image]
  ext p
  constructor
  · rintro ⟨a,b,c,d⟩
    refine ⟨p 0,⟨b,c⟩,?_⟩
    ext i; fin_cases i; exacts [rfl,a.symm,d.symm]
  rintro ⟨t,h,rfl⟩
  exact ⟨rfl,h.1,h.2,rfl⟩

theorem elbow_eq {D H a y u : ℝ} (hx : a+u ≤ D) (hz : u ≤ H) :
    elbow a D H y u = shift a '' (bend (y,u) '' Icc (a+u-D) (H-u)) := by
  rw [image_image]
  have pos (t : ℝ) : shift a (bend (y,u) t) =
      (!₂[a+(u+max 0 (-t)),y,u+max 0 t] : Space) := by
    ext i; fin_cases i
    · rfl
    · exact zero_add y
    exact zero_add _
  ext p
  constructor
  · rintro ⟨y,upper,high,⟨e,k⟩|⟨e,k⟩⟩
    · refine ⟨p 2-u,⟨by linarith,by linarith⟩,?_⟩
      dsimp only
      rw [pos,max_eq_left (by linarith),max_eq_right (sub_nonneg.mpr k),add_zero,
        add_sub_cancel,← e,← y]
      ext i; fin_cases i <;> rfl
    refine ⟨a+u-p 0,⟨by linarith,by linarith⟩,?_⟩
    dsimp only
    rw [pos,max_eq_right (by linarith),max_eq_left (by linarith),add_zero,
      show a+(u+-(a+u-p 0)) = p 0 by ring,← e,← y]
    ext i; fin_cases i <;> rfl
  rintro ⟨t,⟨l,r⟩,rfl⟩
  dsimp only
  rw [pos]
  change y = y ∧ a+(u+max 0 (-t)) ≤ D ∧ u+max 0 t ≤ H ∧ _
  have x : max 0 (-t) ≤ D-a-u := max_le (by linarith) (by linarith)
  have z : max 0 t ≤ H-u := max_le (by linarith) r
  refine ⟨rfl,by linarith,by linarith,?_⟩
  rcases le_total 0 t with h|h
  · left
    change a+(u+max 0 (-t)) = a+u ∧ u ≤ u+max 0 t
    rw [max_eq_left (neg_nonpos.mpr h),max_eq_right h]; constructor <;> linarith
  right
  change u+max 0 t = u ∧ a+u ≤ a+(u+max 0 (-t))
  rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]; constructor <;> linarith

namespace Rack

open Warp

variable {R k : ℕ} {D : ℝ} (B : Rack R k D)

lemma mirror (p : Space) : B.warp (reflectX p) = reflectX (B.warp p) := by
  have neg (x : ℝ) : pad (L R) (-x) = pad (L R) x := by rw [pad,pad,abs_neg]
  ext i; fin_cases i
  · change across (L R) (B.roof (p 1)) (-(p 0)) = -across (L R) (B.roof (p 1)) (p 0)
    rw [across,across,show -p 0-L R = -(p 0+L R) by ring,
      show -p 0+L R = -(p 0-L R) by ring,neg,neg]; ring
  · rfl
  rfl

lemma staysD (y : ℝ) : across (L R) (B.roof y) D = D :=
  fixedX B.size (by linarith [B.room,B.size,le_abs_self D]) _

lemma staysNegD (y : ℝ) : across (L R) (B.roof y) (-D) = -D :=
  fixedX B.size (by rw [abs_neg]; linarith [B.room,B.size,le_abs_self D]) _

lemma staysH (y : ℝ) : Warp.up (L R) (B.roof y) (100*L R) = 100*L R :=
  fixedZ B.size (by linarith [B.size,le_abs_self (100*L R)]) _

lemma movesL (y : ℝ) : across (L R) (B.roof y) (L R) = L R + B.roof y :=
  right B.size (by rw [sub_self,abs_zero]; linarith [B.size]) _

lemma movesZero (y : ℝ) : Warp.up (L R) (B.roof y) 0 = B.roof y := by
  rw [top B.size (by rw [abs_zero]; linarith [B.size]),zero_add]

private lemma trace (s t : Set Space) (e : ∀ p, B.warp p ∈ t ↔ p ∈ s) : B.warp '' s = t := by
  have eq : B.warp ⁻¹' t = s := Set.ext e
  rw [← eq,image_preimage_eq _ B.homeomorph.surjective]

theorem bar_image (y : ℝ) : B.warp '' bar D y 0 = bar D y (B.roof y) := by
  apply B.trace
  intro p
  change p 1 = y ∧ -D ≤ across (L R) (B.roof (p 1)) (p 0) ∧
    across (L R) (B.roof (p 1)) (p 0) ≤ D ∧ Warp.up (L R) (B.roof (p 1)) (p 2) = B.roof y ↔ _
  by_cases h : p 1 = y
  · subst y
    have a := (B.monotoneX (p 1)).le_iff_le (a := -D) (b := p 0)
    have b := (B.monotoneX (p 1)).le_iff_le (a := p 0) (b := D)
    have c := (B.monotoneZ (p 1)).injective.eq_iff (a := p 2) (b := 0)
    rw [B.staysNegD] at a; rw [B.staysD] at b; rw [B.movesZero] at c
    rw [a,b,c]; rfl
  simp [h,bar]

theorem elbow_image (y : ℝ) : B.warp '' elbow (L R) D (100*L R) y 0 =
    elbow (L R) D (100*L R) y (B.roof y) := by
  apply B.trace
  intro p
  by_cases h : p 1 = y
  · subst y
    have m := B.monotoneX (p 1)
    have n := B.monotoneZ (p 1)
    have a := m.le_iff_le (a := p 0) (b := D)
    have b := n.le_iff_le (a := p 2) (b := 100*L R)
    have c := m.le_iff_le (a := L R) (b := p 0)
    have d := n.le_iff_le (a := 0) (b := p 2)
    have e := m.injective.eq_iff (a := p 0) (b := L R)
    have f := n.injective.eq_iff (a := p 2) (b := 0)
    rw [B.staysD] at a; rw [B.staysH] at b; rw [B.movesL] at c e; rw [B.movesZero] at d f
    have x : B.warp p 0 = across (L R) (B.roof (p 1)) (p 0) := rfl
    have z : B.warp p 2 = Warp.up (L R) (B.roof (p 1)) (p 2) := rfl
    simp only [elbow,mem_ofPred,x,z,show B.warp p 1 = p 1 from rfl,add_zero,a,b,c,d,e,f]
  exact iff_of_false (fun a => h a.1) (fun a => h a.1)

end Rack

#print axioms elbow_eq
#print axioms Rack.bar_image
#print axioms Rack.elbow_image

end Diao
end
