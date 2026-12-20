module

public import Diao.Rope
import Mathlib.Topology.TietzeExtension

/-!
Changing the heights of the points in a regular projection. The scale of
the vertical affine map must be prescribed only on the finite set of
crossings. With this scale fixed, the translations descend to the projected
image, including its crossings. Neither extension needs any smoothness.
-/

@[expose] public section

open Function Set Topology
open scoped InnerProductSpace

noncomputable section
namespace Diao

def height (d x : Space) : ℝ := ⟪d,x⟫_ℝ / ⟪d,d⟫_ℝ
def foot (d x : Space) : Space := x - height d x • d
def raiseTo (d x : Space) (u : ℝ) : Space := foot d x + u • d

variable {d : Space}

@[fun_prop] theorem continuous_height (d : Space) : Continuous (height d) := by
  unfold height; fun_prop

@[fun_prop] theorem continuous_foot (d : Space) : Continuous (foot d) := by
  unfold foot; fun_prop

theorem height_add (hd : d ≠ 0) (x : Space) (u : ℝ) :
    height d (x + u • d) = height d x + u := by
  simp only [height, inner_add_right, real_inner_smul_right, add_div,
    mul_div_cancel_right₀ _ (real_inner_self_pos.mpr hd).ne']

theorem foot_add (hd : d ≠ 0) (x : Space) (u : ℝ) : foot d (x + u • d) = foot d x := by
  rw [foot, height_add hd, add_smul, add_sub_add_right_eq_sub]; rfl

theorem foot_inner (hd : d ≠ 0) (x : Space) : ⟪d,foot d x⟫_ℝ = 0 := by
  rw [foot, inner_sub_right, real_inner_smul_right, height,
    div_mul_cancel₀ _ (inner_self_ne_zero.mpr hd), sub_self]

theorem height_raiseTo (hd : d ≠ 0) (x : Space) (u : ℝ) : height d (raiseTo d x u) = u := by
  rw [raiseTo, height_add hd, height, foot_inner hd, zero_div, zero_add]

theorem foot_raiseTo (hd : d ≠ 0) (x : Space) (u : ℝ) : foot d (raiseTo d x u) = foot d x := by
  rw [foot, height_raiseTo hd, raiseTo, add_sub_cancel_right]

@[simp] theorem raiseTo_height (d x : Space) : raiseTo d x (height d x) = x :=
  sub_add_cancel _ _

theorem foot_eq_iff (hd : d ≠ 0) {x y : Space} :
    foot d x = foot d y ↔ ∃ t : ℝ, t • d = x - y := by
  constructor
  · intro eq
    refine ⟨height d x - height d y, ?_⟩
    rw [sub_smul, eq_sub_iff_add_eq]
    unfold foot at eq
    rw [sub_add_eq_add_sub, add_sub_assoc, ← eq]
    abel
  rintro ⟨u,hu⟩
  rw [sub_eq_iff_eq_add.mp hu.symm, add_comm, foot_add hd]

/-- Quotient descent followed by a Tietze extension to the whole ambient space. -/
theorem extend_fibres {X : Type} [TopologicalSpace X] [CompactSpace X]
    (p : X → Space) (hp : Continuous p) (f : X → ℝ) (hf : Continuous f)
    (same : ∀ x y, p x = p y → f x = f y) : ∃ b : C(Space, ℝ), ∀ x, b (p x) = f x := by
  let q : C(X, range p) := ⟨rangeFactorization p, hp.rangeFactorization⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous
    rangeFactorization_surjective
  let g : C(X, ℝ) := ⟨f,hf⟩
  have hg : FactorsThrough g q := fun {x y} e => same x y (congrArg Subtype.val e)
  obtain ⟨b,hb⟩ := (hq.lift g hg).exists_restrict_eq (isCompact_range hp).isClosed
  exact ⟨b,fun x => (DFunLike.congr_fun hb (q x)).trans
    (DFunLike.congr_fun (hq.lift_comp g hg) x)⟩

/-- Apply `u ↦ c(y) u + b(y)` on the whole line over `y`, continuously
interpolating both coefficients from those of the identity. -/
theorem isotopic_height {K : Set Space} {h : Space → ℝ} (hd : d ≠ 0)
    (c b : C(Space, ℝ)) (hc : ∀ y, 0 < c y)
    (agree : ∀ x ∈ K, c (foot d x) * height d x + b (foot d x) = h x) :
    Isotopic K ((fun x => raiseTo d x (h x)) '' K) := by
  let a (t : unitInterval) (y : Space) := 1 - (t:ℝ) + t * c y
  let v (t : unitInterval) (y : Space) := (t:ℝ) * b y
  have pos (t : unitInterval) (y : Space) : 0 < a t y := by
    unfold a
    rcases t.property.1.eq_or_lt with e|ht
    · simp only [← e, sub_zero, zero_mul, add_zero, zero_lt_one]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos ht (hc _))
  let F (t : unitInterval) (x : Space) :=
    raiseTo d x (a t (foot d x) * height d x + v t (foot d x))
  let G (t : unitInterval) (x : Space) :=
    raiseTo d x ((height d x - v t (foot d x)) / a t (foot d x))
  have left (t : unitInterval) (x : Space) : G t (F t x) = x := by
    unfold G F
    rw [height_raiseTo hd, foot_raiseTo hd, add_sub_cancel_right,
      mul_div_cancel_left₀ _ (pos _ _).ne', raiseTo, foot_raiseTo hd, ← raiseTo, raiseTo_height]
  have right (t : unitInterval) (x : Space) : F t (G t x) = x := by
    unfold F G
    rw [height_raiseTo hd, foot_raiseTo hd, mul_div_cancel₀ _ (pos _ _).ne', sub_add_cancel]
    rw [raiseTo, foot_raiseTo hd, ← raiseTo, raiseTo_height]
  have cf : Continuous (fun z : unitInterval × Space => F z.1 z.2) := by
    unfold F raiseTo a v; fun_prop
  have cg : Continuous (fun z : unitInterval × Space => G z.1 z.2) := by
    have ne (z : unitInterval × Space) : a z.1 (foot d z.2) ≠ 0 := (pos _ _).ne'
    unfold G raiseTo v
    exact (continuous_foot d |>.comp continuous_snd).add
      (((((continuous_height d).comp continuous_snd).sub (by fun_prop)).div
        (by unfold a; fun_prop) ne).smul continuous_const)
  let H : unitInterval × Space ≃ₜ unitInterval × Space :=
    { toFun := fun p => (p.1, F p.1 p.2)
      invFun := fun p => (p.1, G p.1 p.2)
      left_inv := fun p => Prod.ext rfl (left p.1 p.2)
      right_inv := fun p => Prod.ext rfl (right p.1 p.2)
      continuous_toFun := continuous_fst.prodMk cf
      continuous_invFun := continuous_fst.prodMk cg }
  refine ⟨H,fun _ => rfl,fun x => Prod.ext rfl ?_,image_congr ?_⟩
  · change F 0 x = x
    simp [F,a,v]
  intro x hx
  change F 1 x = raiseTo d x (h x)
  simp [F,a,v,agree x hx]

end Diao
end
