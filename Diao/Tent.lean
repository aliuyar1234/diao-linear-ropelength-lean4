module

public import Diao.Equator

/-! Bend the incident sides of a triangle onto the seam. Its interior
lies strictly on one side and its tip has a relative neighborhood of
that side. Along every open ray the change of coordinates is linear. -/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao.Plot.Equator
open Surgery (Sphere)
open Diagram (Grid)
open Paint.Wedge

variable {A : Seam} (B : Equator A) {r : ℝ} (b : Bool)

@[simp] lemma sign_sign (x : ℝ) : signed b (signed b x) = x := by cases b <;> simp [signed]

def tent (y : ℝ) (hr : 0 < r) : Grid ≃ₜ Grid where
  toFun p := (signed b (r*(p.1-|p.2|)),y+r*p.2)
  invFun q := (signed b q.1/r + |(q.2-y)/r|,(q.2-y)/r)
  left_inv p := by simp [mul_div_cancel_left₀ _ hr.ne']
  right_inv p := by simp [mul_div_cancel₀ _ hr.ne']
  continuous_toFun := by cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  continuous_invFun := by cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

variable (y : ℝ) (hr : 0 < r)

@[simp] lemma tent_zero : tent b y hr 0 = (0,y) := by cases b <;> simp [tent,signed]

lemma height (p) : B.line (tent b y hr p) ∈ A.side b ↔ |p.2| < p.1 := by
  rw [line,B.side]
  change 0 < signed b (signed b (r*(p.1-|p.2|))) ↔ _
  rw [sign_sign,mul_pos_iff_of_pos_left hr,sub_pos]

lemma region (p) : p ∈ M ↔ p.1 ≤ 1 ∧ |p.2| ≤ p.1 := by simp [M,cell,abs_le]

lemma open_region (p) : p ∈ interior M ↔ p.1 < 1 ∧ |p.2| < p.1 := by
  simp [M,interior_iff,abs_lt]

lemma tent_sides {p : Grid} (m : p ∈ M) : dist (tent b y hr p) (0,y) ≤ r := by
  rw [region] at m
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  change |signed b (r*(p.1-|p.2|)) - 0| ≤ r ∧ |y+r*p.2-y| ≤ r
  rw [sub_zero,abs_signed,abs_mul,add_sub_cancel_left,abs_mul,abs_of_pos hr,
    abs_of_nonneg (sub_nonneg.mpr m.2)]
  exact ⟨mul_le_of_le_one_right hr.le (by linarith [m.1,abs_nonneg p.2]),
    mul_le_of_le_one_right hr.le (m.2.trans m.1)⟩

lemma shade {X : Set Sphere} (fin : X.Finite) (m : y ∈ Ioo (0:ℝ) 1) :
    ∃ r, ∃ hr : 0 < r, (∀ p ∈ M, (tent b y hr p).2 ∈ Ioo (0:ℝ) 1) ∧
      ∃ c : Corner (B.line (0,y)) (A.side b) X, c.f = B.line ∘ tent b y hr ∧
      interior (c.f '' M) ⊆ A.side b := by
  let v : Grid := (0,y)
  let Z := X \ {B.line v}
  have no : B.line v ∉ Z := fun h => h.2 rfl
  have near : ∀ᶠ q in 𝓝 v, q.2 ∈ Ioo (0:ℝ) 1 ∧ B.line q ∉ Z :=
    Eventually.and (continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds m))
      (B.cont.continuousAt.eventually (fin.sdiff.isClosed.isOpen_compl.mem_nhds no))
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  let T := tent b y hr
  let f := B.line ∘ T
  have all (p) (hp : p ∈ M) : (T p).2 ∈ Ioo (0:ℝ) 1 ∧ f p ∉ Z := h (tent_sides b y hr hp)
  have c : Continuous f := B.cont.comp T.continuous
  have op : IsOpenMap f := B.op.comp T.isOpenMap
  have i : InjOn f M := by
    have sub (p) (hp : p ∈ M) : (T p).2 ∈ Ico 0 (0+1:ℝ) := by
      rw [zero_add]; exact Ioo_subset_Ico_self (all p hp).1
    intro p hp q hq e
    exact T.injective (wrap_inj (sub p hp) (sub q hq) (B.emb.injective e))
  have z : f 0 = B.line (0,y) := by simp [f,T]
  obtain ⟨core,rim⟩ := Paint.inside (M := M) (compact lt) c.continuousOn i
  refine ⟨r,hr,fun p hp => (all p hp).1,⟨f,c.continuousOn,i,z,?_,?_,?_⟩,rfl,?_⟩
  · rw [← z,← op.map_nhds_eq c.continuousAt,eventually_map]
    filter_upwards [continuous_fst.continuousAt.eventually (eventually_lt_nhds
      (show (0:Grid).1 < (1:ℝ) from zero_lt_one))] with p hp a
    exact core.subset (mem_image_of_mem _ ((open_region _).mpr ⟨hp,(B.height b y hr p).mp a⟩))
  · rw [← rim]
    rintro _ ⟨⟨t,s⟩,k,rfl⟩ u
    have a := abs_lt.mp ((B.height b y hr (t,s)).mp u)
    obtain ⟨_,d|d|d⟩ := (border lt).mp k
    · change t = 1 at d; subst t
      exact ⟨s,a,by simp [ray]⟩
    · change s = -1*t at d; exact (a.1.ne (by simpa using d.symm)).elim
    change s = 1*t at d; exact (a.2.ne (by simpa using d)).elim
  · rintro x hx ne ⟨p,hp,rfl⟩
    exact (all p hp).2 ⟨hx,ne⟩
  change interior (f '' M) ⊆ _
  rw [← core]
  rintro _ ⟨p,hp,rfl⟩
  exact (B.height b y hr p).mpr ((open_region p).mp hp).2

lemma tent_ray (s : ℝ) (t : unitInterval) : tent b y hr (ray s t) =
    (signed b (r*(1-|s|)*t.val),y+r*s*t.val) := by
  change (signed b (r*(t.val-|s*t.val|)),y+r*(s*t.val)) = _
  rw [abs_mul,abs_of_nonneg t.property.1,← mul_assoc,
    show r*(t.val-|s| * t.val) = r*(1-|s|)*t.val by ring]

#print axioms shade

end Diao.Plot.Equator
end
