module

public import Diao.Tangent

/-! Shift the zero level of a cylinder only to the negative side. The
profile is positive and locally constant about every ordinary vertex,
and is the absolute value of the angular displacement near a pole. -/

@[expose] public section

open Set Function Topology Filter Metric

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)
open Diagram (Grid)

theorem uniform {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set Y}
    (hc : IsCompact K) {x : X} {P : X → Y → Prop}
    (ev : ∀ y ∈ K, ∀ᶠ q in 𝓝 (x,y), P q.1 q.2) : ∀ᶠ a in 𝓝 x, ∀ y ∈ K, P a y := by
  let R := {q : X × Y | P q.1 q.2}
  have sub : ({x} : Set X) ×ˢ K ⊆ interior R := by
    rintro ⟨_,y⟩ ⟨rfl,hy⟩; exact mem_interior_iff_mem_nhds.mpr (ev y hy)
  obtain ⟨U,_,op,_,u,v,h⟩ := generalized_tube_lemma isCompact_singleton hc isOpen_interior sub
  filter_upwards [op.mem_nhds (u (mem_singleton x))] with a m y hy
  exact interior_subset (h (show (a,y) ∈ U ×ˢ _ from ⟨m,v hy⟩))

private theorem profile {T : Set Phase} (fin : T.Finite) :
    ∃ h : C(Phase,ℝ), (∀ a, 0 ≤ h a) ∧ (∀ a ∉ T, 0 < h a) ∧
      ∀ a ∈ T, ∀ᶠ s in 𝓝 a, h s = dist s a := by
  induction T,fin using Set.Finite.induction_on with
  | empty => exact ⟨⟨fun _ => 1,continuous_const⟩,fun _ => zero_le_one,fun _ _ => one_pos,by simp⟩
  | @insert a T n _ ih =>
    obtain ⟨h,p,d,m⟩ := ih
    refine ⟨⟨fun q => min (h q) (dist q a),h.continuous.min (continuous_id.dist continuous_const)⟩,
      fun q => le_min (p _) dist_nonneg,?_,?_⟩
    · intro x k
      exact lt_min (d _ (fun v => k (.inr v))) (dist_pos.mpr fun e => k (.inl e))
    rintro x (rfl|v)
    · have l : ∀ᶠ q in 𝓝 x, dist q x < h q :=
        (continuous_id.dist continuous_const).continuousAt.eventually_lt h.continuous.continuousAt
          (by simpa using d _ n)
      exact l.mono fun _ k => min_eq_right k.le
    have z : h x = 0 := (m x v).self_of_nhds.trans (dist_self _)
    have l : ∀ᶠ q in 𝓝 x, h q < dist q a := h.continuous.continuousAt.eventually_lt
      (continuous_id.dist continuous_const).continuousAt (z.trans_lt
        (dist_pos.mpr (by rintro rfl; exact n v)))
    exact (l.and (m x v)).mono fun _ k => (min_eq_left k.1.le).trans k.2

variable {I : Type} {S : Strings I} {A : Seam} {W : Set Sphere} {B : Adapted A S}

structure Relief (B : Adapted A S) (W : Set Sphere) where
  h : C(Phase,ℝ)
  nonneg : ∀ a, 0 ≤ h a
  zero : ∀ a, h a = 0 ↔ B.f (0,a) ∈ W
  flat : ∀ a, B.f (0,a) ∈ S.X \ W → ∀ᶠ q in 𝓝 a, h q = h a
  angle : ∀ y : ℝ, B.line (0,y) ∈ W → ∀ᶠ s : ℝ in 𝓝 y, h s = |s-y|

namespace Relief

theorem exists_for (B : Adapted A S) (fin : W.Finite) : Nonempty (Relief B W) := by
  let f a := B.f (0,a)
  obtain ⟨g,pos,off,near⟩ := profile (fin.preimage B.angular_inj.injOn)
  have small : ∀ᶠ r in 𝓝 (0:ℝ), ∀ a ∈ f ⁻¹' (S.X \ W), r < g a :=
    (eventually_all_finite (S.fin.sdiff.preimage B.angular_inj.injOn)).mpr
      (fun a m => eventually_lt_nhds (off _ m.2))
  obtain ⟨r,hr,hr'⟩ := (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) |>.and
    (eventually_nhdsWithin_of_eventually_nhds small)).exists
  change 0 < r at hr
  let h : C(Phase,ℝ) := ⟨fun a => min r (g a),continuous_const.min g.continuous⟩
  have flat (a) (m : f a ∈ S.X \ W) : ∀ᶠ t in 𝓝 a, h t = r := by
    have l := g.continuous.continuousAt.eventually (eventually_gt_nhds (hr' a m))
    exact l.mono fun _ k => min_eq_left k.le
  refine ⟨h,fun _ => le_min hr.le (pos _),?_,fun a m =>
    (flat a m).mono fun _ k => k.trans (flat a m).self_of_nhds.symm,?_⟩
  · intro a
    exact ⟨fun e => by_contra fun k => (lt_min hr (off a k)).ne' e,fun m =>
      (min_eq_right (by rw [(near _ m).self_of_nhds,dist_self]; exact hr.le)).trans
        ((near _ m).self_of_nhds.trans (dist_self _))⟩
  intro y m
  have bound : ∀ᶠ t in 𝓝 y, |t-y| < min r (1/2) := by
    have c : Continuous (fun s : ℝ => |s-y|) := (continuous_id.sub continuous_const).abs
    exact c.continuousAt.eventually (eventually_lt_nhds (by simpa using
      (lt_min hr (by norm_num : (0:ℝ) < 1/2))))
  filter_upwards [bound,(AddCircle.continuous_mk' (1:ℝ)).continuousAt.eventually (near y m)] with t b e
  change min r (g t) = _
  change g t = dist (t : Phase) y at e
  rw [e,dist_eq_norm,← AddCircle.coe_sub,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one]; exact (lt_min_iff.mp b).2.le),min_eq_right (lt_min_iff.mp b).1.le]

variable (H : Relief B W) (d : ℝ)

def slide : Cylinder ≃ₜ Cylinder where
  toFun q := (q.1-d*H.h q.2,q.2)
  invFun q := (q.1+d*H.h q.2,q.2)
  left_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  right_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def shear (q : Grid) : Grid := (q.1-d*H.h q.2,q.2)

@[fun_prop] theorem cont_shear : Continuous (H.shear d) := by
  unfold shear
  exact (continuous_fst.sub (continuous_const.mul (H.h.continuous.comp
    ((AddCircle.continuous_mk' _).comp continuous_snd)))).prodMk continuous_snd

def f := B.f ∘ H.slide d
def line := B.line ∘ H.shear d

lemma emb : IsOpenEmbedding (H.f d) := B.emb.comp (H.slide d).isOpenEmbedding
lemma line_eq : H.line d = H.f d ∘ wrap := rfl

lemma at_pole {y : ℝ} (m : B.line (0,y) ∈ W) : H.shear d (0,y) = (0,y) := by
  simp only [shear,(H.zero y).mpr m,mul_zero,sub_zero]

#print axioms exists_for
#print axioms emb

end Relief
end Diao.Plot
end
