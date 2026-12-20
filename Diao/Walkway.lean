module

public import Diao.Iris

/-! The bypass strip has the original label at both ends. -/

@[expose] public section

open Set Function Topology Metric

noncomputable section
namespace Diao.Material.Caps.Route.Slice
open Paint.Radial (disk)
open Paint.Radial renaming point → beam

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} {R : C.Route q} {r : ℝ} (L : R.Slice r) (j : R.Whole)

def radius (u : unitInterval) := (2-u.val)*L.t j

lemma within (u) : L.radius j u ∈ Icc (L.t j) (2*L.t j) := by
  unfold radius; constructor <;> nlinarith [L.pos j,u.property.1,u.property.2]

lemma sun (u) : 0 < L.radius j u := (L.pos j).trans_le (L.within j u).1

def ann (a : Label (p.n j) × unitInterval) := L.roll j (L.radius j a.2) a.1

lemma ann_cont : Continuous (L.ann j) := by
  unfold ann roll beam radius
  have := (C.emb j).continuous
  fun_prop

lemma ann_inj : Injective (L.ann j) := by
  intro a b e
  obtain ⟨k,m⟩ := Paint.Radial.eq (C.emb j) (L.sun _ _) (L.sun _ _) (L.s.H.symm.injective e)
  exact Prod.ext ((L.dial j).injective m) (Subtype.ext (sub_right_injective
    (mul_right_cancel₀ (L.pos j).ne' k)))

lemma ann_path (a) : L.ann j a ∈ D.upper '' D.knot ↔ a.1 ∈ range label :=
  L.passing j ⟨(L.within _ _).1,(L.within _ _).2.trans (L.small j).le⟩ _

lemma ann_range : range (L.ann j) = L.s.H ⁻¹' L.bridge j := by
  rw [bridge,L.round,Paint.Radial.inside (C.emb _) (L.pos j),wide,disk,
    ← image_sdiff (C.emb j).injective,L.pull]
  refine subset_antisymm (range_subset_iff.mpr fun a => ?_) ?_
  · refine ⟨_,⟨L.radius j a.2 • Paint.Radial.w (L.dial j a.1),?_,rfl⟩,rfl⟩
    rw [mem_sdiff,mem_closedBall_zero_iff,mem_ball_zero_iff,Paint.Radial.radial (L.sun _ _).le]
    exact ⟨(L.within _ _).2,(L.within _ _).1.not_gt⟩
  rintro _ ⟨_,⟨x,⟨a,b⟩,rfl⟩,rfl⟩
  rw [mem_closedBall_zero_iff] at a; rw [mem_ball_zero_iff,not_lt] at b
  obtain ⟨z,k⟩ := Paint.Radial.polar ((L.pos j).trans_le b) rfl
  obtain ⟨y,rfl⟩ := (L.dial j).surjective z
  have c : ‖x‖/L.t j ∈ Icc (1:ℝ) 2 := ⟨(one_le_div (L.pos j)).mpr b,(div_le_iff₀ (L.pos j)).mpr a⟩
  let u : unitInterval := ⟨2-‖x‖/L.t j,by constructor <;> linarith [c.1,c.2]⟩
  have h : L.radius j u = ‖x‖ := by
    change (2-(2-‖x‖/L.t j))*L.t j = _
    rw [sub_sub_cancel,div_mul_cancel₀ _ (L.pos j).ne']
  exact ⟨(y,u),congrArg (L.s.H.symm ∘ C.k j) (by rw [h,k])⟩

lemma ann_new (x) : L.ann j (x,Bypass.atEnd false) = L.roll j (2*L.t j) x := by
  change L.roll j ((2-0)*L.t j) x = _; rw [sub_zero]

lemma ann_old (x) : L.ann j (x,Bypass.atEnd true) = (p.names j).edge x := by
  change L.roll j ((2-1)*L.t j) x = _; rw [show (2:ℝ)-1 = 1 by norm_num,one_mul,L.roll_old]

#print axioms ann_range

end Diao.Material.Caps.Route.Slice
end
