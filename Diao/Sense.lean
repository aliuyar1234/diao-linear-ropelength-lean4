module

public import Diao.Match

/-!
Which way does a chart run around a seam? Use lifts of increasing
perimeter coordinates going once round in each frame. This test also
determines the sign when there are fewer than three labeled points.
-/

@[expose] public section

open Function
open Set hiding center

noncomputable section
namespace Diao

open Rack

structure Dial (n : ℕ) (T : ℝ) where
  pos : 0 < T
  f : ℝ → ℝ
  cont : Continuous f
  inc : StrictMonoOn f (Icc 0 (Belt.period n))
  lap : f (Belt.period n) = f 0 + T

abbrev Cuff (n : ℕ) := Label n × Depth

structure Sense {n : ℕ} (b : Bool) (k : Fin (n+1)) (α : Cuff n ≃ₜ Cuff n) : Prop where
  level : ∀ z, (α z).2 = z.2
  names : ∀ i, α (label i,center) = (label (Stamp.order b k i),center)
  direction : ∃ T, ∃ l r : Dial n T,
    ∀ x ∈ Ico 0 (Belt.period n), ∀ y ∈ Ico 0 (Belt.period n), ∀ u,
      α ((x : Label n),u) = ((y : Label n),u) ↔ ∃ i : ℤ, signed b (l.f x) + i*T = r.f y

namespace Square

private lemma reversed (k : ℤ) (p : Point) :
    flipX false ((turn ^ k) p) = (turn ^ (-k)) (flipX false p) := by
  have h (m : ℤ) : turn ^ (m + 4*(k/4)) = turn ^ m := by
    rw [zpow_add,zpow_mul,turn_four,one_zpow,mul_one]
  have e := h (k%4)
  rw [Int.emod_add_mul_ediv] at e
  apply (turn ^ k).injective
  rw [zpow_neg,← IsometryEquiv.mul_apply (turn ^ k) (turn ^ k)⁻¹,mul_inv_cancel,e]
  have lo := Int.emod_nonneg k (by decide : (4:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos k (by decide : (4:ℤ) > 0)
  generalize k % 4 = i at *
  interval_cases i <;> norm_num [pow_succ,IsometryEquiv.mul_apply,flipX,signed,turn]

theorem reflect {S u : ℝ} (hs : 0 < S) (hu : |u| ≤ S/4) (s : ℝ) :
    flipX false (place S s u) = place S (2*S-s) u := by
  have base (x : ℝ) (hx : x ∈ Ico 0 (2*S)) : place S x u = side S x u := by
    have a : ⌊x/(2*S)⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg hx.1 (by positivity),(div_lt_one (by positivity)).mpr hx.2⟩
    simp only [place,a,Int.cast_zero,zero_mul,sub_zero,zpow_zero]; rfl
  have endPt : place S (2*S) u = side S (2*S) u := by
    have h := place_turn hs 1 0 u
    rw [base _ ⟨le_rfl,by positivity⟩,Int.cast_one,one_mul,zero_add,zpow_one] at h
    rw [h,side,side,(ends hu).1,(ends hu).2]
    change (S+u,- -(S+u)) = _; rw [neg_neg]
  let k := ⌊s/(2*S)⌋
  let x := s-k*(2*S)
  have hx : x ∈ Ico 0 (2*S) := by
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mp (Int.floor_le _)),?_⟩
    unfold x k; linarith only [(div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one (s/(2*S)))]
  have alt : place S (2*S-x) u = side S (2*S-x) u := by
    rcases hx.1.eq_or_lt with h|h
    · rw [← h,sub_zero]; exact endPt
    exact base _ ⟨by linarith [hx.2],by linarith⟩
  have e : s = x + k*(2*S) := (sub_add_cancel _ _).symm
  rw [e,show 2*S-(x+k*(2*S)) = 2*S-x+↑(-k)*(2*S) by push_cast; ring,
    place_turn hs,place_turn hs,reversed,base x hx,alt]
  congr 1
  refine Prod.ext ?_ rfl
  change -along S x u = along S (2*S-x) u
  simp only [along,ramp,sub_sub_cancel]; ring

end Square

namespace Stamp

variable {n R : ℕ} (d : Roll) (b : Bool) (k : Fin (n+1))

lemma decorate_inj (R) : Injective (decorate R) := by
  rintro ⟨x,y⟩ ⟨t,v⟩ eq
  obtain ⟨rfl,h⟩ := Prod.mk.inj eq
  congr 1
  split_ifs at h <;> linarith [Slot.nonneg R x]

def clock (W : Window n) (base : ℝ) : Dial n (8*W.S) where
  pos := mul_pos (by norm_num) W.face.pos
  f x := Belt.abscissa W.S W.marks x - base
  cont := (Belt.coord_cont W.S (p := fun _ : ℝ => W.marks)
    (fun _ => continuous_const) continuous_id).1.sub continuous_const
  inc := by
    intro x hx y hy lt
    have e := Belt.strict W.face.pos (W.rows.order (right_mem_Icc.mpr zero_le_one)) hx hy lt
    dsimp only [Window.marks]; linarith
  lap := by rw [(Belt.seam W.S W.marks).1]; ring

private lemma remove_roll (hr : 0 < R) (s u : ℝ) :
    d.rev.flat (Square.place (L R) s u) =
      Square.place (L R) (L R + (s-origin R d)) u := by
  have p : 0 < L R := by unfold L; positivity
  apply d.flat_inj
  rw [d.flat_rev,← d.rotation,← Square.place_turn p]
  congr 1; unfold origin; push_cast; ring

private theorem normalize {x : ℝ} (hx : x ∈ Ico 0 (Belt.period n)) (u : Depth) :
    normal d b k (x,u) = decorate (dim n) (Square.place (L (dim n)) (L (dim n) +
      signed b ((clock (face n d b k) (origin (dim n) d)).f x)) u) := by
  let R := dim n
  have hr : 0 < R := pos n
  have p : 0 < L R := by unfold L; positivity
  let W := face n d b k
  obtain ⟨y,hy,i,eq⟩ := Square.reduce p (Belt.abscissa (L R) W.marks x)
  have e : W.face.relief y = Slot.comb R (y-origin R d) := by
    simp [W,face,Window.standard,Window.single,Bank.relief,origin,R]
  have v : |(u:ℝ)| ≤ L R/4 := by linarith [sharp hr u]
  change flipX b (d.rev.flat (W.patch.map (x,u))) = decorate R (Square.place (L R)
    (L R + signed b (Belt.abscissa (L R) W.marks x - origin R d)) u)
  rw [W.patch_reading _ hx _ hy i eq,e,show W.S = L R from rfl,graphic d hr u hy,flip_decorate,
    ← Square.period p y (u:ℝ) i,← eq,remove_roll d hr]
  cases b
  · rw [Square.reflect p v]; simp only [signed,Bool.false_eq_true,ite_false]
    congr 2; ring
  rfl

theorem orientation : Sense b k (rename d b k) := by
  let R := dim n
  have h : 0 < R := pos n
  have p : 0 < L R := by unfold L; positivity
  refine ⟨depth d b k,names d b k,8*L R,clock (face n d b k) (origin R d),clock (plain n) (L R),?_⟩
  intro x hx y hy u
  have e : (plain n).patch.map (rename d b k (x,u)) = normal d b k (x,u) :=
    (relabel d b k).choose_spec.1 _
  have f : (plain n).patch.map (y,u) = decorate R (Square.place (L R)
      (L R + (clock (plain n) (L R)).f y) u) := by
    have a := normalize ⟨false,true⟩ true 0 hy u
    have z : origin R ⟨false,true⟩ = L R := by simp [origin,Roll.index]
    rw [show origin (dim n) _ = L R from z] at a
    exact a
  have v : |(u:ℝ)| ≤ L R/4 := by linarith [sharp h u]
  rw [← (plain n).patch.inj.eq_iff,e,f,normalize d b k hx u,(decorate_inj R).eq_iff,
    Square.identify p v v,and_iff_right rfl]
  exact exists_congr fun i => by rw [add_assoc,add_right_inj]

end Stamp

#print axioms Square.reflect
#print axioms Stamp.orientation

end Diao
end
