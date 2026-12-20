module

public import Diao.Paper

/-!
Remove the teeth of a standard terminal in one axial unit. At the bare
end the entire annulus consists of concentric squares. The position of
each label on a straight side is independent of the signed depth.
-/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao.Bowl

open Rack Stamp

variable {n R : ℕ} {t y : ℝ}

def brush (R : ℕ) (t : ℝ) (p : Point) : Point :=
  (p.1,p.2 + t * Slot.comb R p.1 * min 1 (max 0 p.2))

@[fun_prop] lemma continuous_brush (R : ℕ) : Continuous (uncurry (brush R)) := by
  unfold uncurry brush; fun_prop

lemma brush_inj (R : ℕ) (h : 0 ≤ t) : Injective (brush R t) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ e
  obtain ⟨rfl,k⟩ := Prod.mk.inj e
  have mono : StrictMono fun y : ℝ => y + t*Slot.comb R x * min 1 (max 0 y) :=
    fun _ _ lt => add_lt_add_of_lt_of_le lt (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (max_le_max le_rfl lt.le)) (mul_nonneg h (Slot.nonneg _ _)))
  exact Prod.ext rfl (mono.injective k)

lemma brush_zero (R p) : brush R 0 p = p := by simp [brush]

def width (n : ℕ) := L (dim n)

lemma large (n) : 1000 ≤ width n := (plain n).large

def bare (z : Cuff n) := brush (dim n) (-1) ((plain n).patch.map z)

theorem continuous_bare : Continuous (bare (n := n)) :=
  (continuous_brush _).comp (continuous_const.prodMk (plain n).patch.map.continuous)

private lemma inverse {p : Point} (u : Depth) (h : ‖p‖ = width n + u) :
    brush (dim n) (-1) (decorate (dim n) p) = p ∧ brush (dim n) 1 p = decorate (dim n) p := by
  rcases p with ⟨y,z⟩
  simp only [Prod.norm_def,Real.norm_eq_abs,width,L] at h
  by_cases small : 100*dim n ≤ |y|
  · simp [brush,decorate,Slot.off small]
  have m : (1:ℝ) ≤ dim n := by exact_mod_cast pos n
  have v : 1 ≤ |z| := by
    rcases max_choice |y| |z| with a|a <;> linarith [u.property.1]
  rcases le_total 0 z with l|l
  · rw [abs_of_nonneg l] at v
    have wz := add_nonneg l (Slot.nonneg (dim n) y)
    simp [brush,decorate,l,max_eq_right wz,min_eq_left v,
      min_eq_left (v.trans (le_add_of_nonneg_right (Slot.nonneg (dim n) y)))]
  rw [abs_of_nonpos l] at v
  simp [brush,decorate,max_eq_left l,show ¬ 0 ≤ z by linarith]

theorem bare_info (x : Label n) (u : Depth) :
    ‖bare (x,u)‖ = width n + u ∧ brush (dim n) 1 (bare (x,u)) = (plain n).patch.map (x,u) := by
  have mem : (plain n).patch.map (x,u) ∈ decorate (dim n) '' {p | ‖p‖ = width n + u} :=
    (normal_layer ⟨false,true⟩ true (n := n) 0 u).subset (mem_range_self x)
  obtain ⟨p,hp,e⟩ := mem
  unfold bare; rw [← e,(inverse u hp).1]
  exact ⟨hp,(inverse u hp).2⟩

theorem bare_inj : Injective (bare (n := n)) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ e
  apply (plain n).patch.inj
  rw [← (bare_info x u).2,← (bare_info y v).2,e]

theorem parallel (x : Label n) (h : |y| ≤ width n/2)
    (e : bare (x,center) = (y,width n)) (u : Depth) : bare (x,u) = (y,width n + u) := by
  let R := dim n
  let S := width n
  have p : 0 < S := lt_of_lt_of_le (by norm_num) (large n)
  let _ : Fact (0 < Belt.period n) := ⟨Belt.pos _⟩
  obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨r,hr,k,eq⟩ := Square.reduce p (Belt.abscissa S (plain n).marks s)
  have at_u (w : Depth) : bare ((s : Label n),w) = Square.place S r w := by
    have b := (plain n).patch_reading s hs r hr k eq w
    have rel : (plain n).face.relief r = Slot.comb R (r-S) := by
      simp [plain,face,Window.standard,Window.single,Bank.relief,Roll.index,R,S,width]
    rw [rel] at b
    have g := graphic ⟨false,true⟩ (pos n) w hr
    rw [show origin (dim n) ⟨false,true⟩ = S by simp [origin,Roll.index,S,width]] at g
    unfold bare
    rw [b,show Square.place (plain n).S r (Slot.comb R (r-S)+w) =
      decorate R (Square.place S r w) from g]
    exact (inverse w (Square.radius p (by linarith [show |(w:ℝ)| ≤ S/8 from sharp (pos n) w]) _)).1
  have fixed (w : Depth) : Square.place S (S+y) w = (y,S+w) := by
    rw [Square.straight p _ (sharp (pos n) w),add_sub_cancel_left]
    unfold S at *; constructor <;> linarith [le_abs_self y,neg_le_abs y]
  have same : Square.place S r center = Square.place S (S+y) center := by
    rw [← at_u,e,fixed]; simp [center,S]
  obtain ⟨_,i,hi⟩ := (Square.identify p (by simp [center]; positivity)
    (by simp [center]; positivity)).mp same
  rw [at_u,← Square.period p r (u:ℝ) i,hi,fixed]

def seat (i : Fin n) := Slot.x (dim n) i

theorem seat_bound (i : Fin n) : |seat i| ≤ width n/2 := by
  obtain ⟨lo,hi⟩ := (Slot.bounds (pos n) (i.isLt.trans_le (pop n))).2.2
  rw [seat,abs_of_nonneg lo,width,L]
  linarith [Nat.cast_nonneg (α := ℝ) (dim n)]

theorem bare_mark (i : Fin n) (u) : bare (label i,u) = (seat i,width n + u) := by
  apply parallel _ (seat_bound i) _ u
  rw [bare,plain_mark]
  have marked := Slot.marked (pos n) (i.isLt.trans_le (pop n))
  have big : 1 ≤ L (dim n) + Slot.z (dim n) i := by
    linarith [(Slot.tooth (pos n) i).1,show 1000 ≤ L (dim n) from large n]
  simp [brush,point,marked,max_eq_right (zero_le_one.trans big),min_eq_left big,seat,width]

theorem seat_inj : Injective (seat (n := n)) := by
  intro i j eq
  have e : label i = label j := (Prod.mk.inj (bare_inj (by
    rw [bare_mark i center,bare_mark j center,eq]))).1
  exact by_contra fun ne => by have h := (plain n).patch.gap i j ne; rw [e,dist_self] at h; norm_num at h

#print axioms bare_info
#print axioms bare_mark
#print axioms seat_inj

end Diao.Bowl
end
