module

public import Diao.Flare

/-! In a flared disk the entire capped shadow is a union of radii,
including their common endpoint exactly when the window has a mark. -/

@[expose] public section

open Set Function Topology Metric

noncomputable section
namespace Diao.Material.Caps
open Plot (Phase)
open Surgery (Sphere)
open Paint.Radial (disk w segment)
open Paint.Radial renaming point → beam

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}

lemma ray_in (C : Caps p) (i) (t) : C.ray i t ∈ disk (C.k (post p i)) 1 :=
  ⟨_,mem_closedBall_zero_iff.mpr ((C.radial i t).trans_le t.property.2),rfl⟩

lemma spoke_iff {i x} : x ∈ C.spoke i ↔ ∃ s ∈ Ioo (0:ℝ) 1, beam (C.k (post p i)) s (C.way i) = x := by
  constructor
  · rintro ⟨⟨t,rfl⟩,n⟩
    exact ⟨t,⟨t.property.1.lt_of_ne (fun e => n (.inl ((congrArg (C.ray i)
      (Subtype.ext e.symm : t = 0)).trans (C.zero i)))),t.property.2.lt_of_ne fun e =>
        n (.inr ((congrArg (C.ray i) (Subtype.ext e : t = 1)).trans (C.one i)))⟩,(C.along _ _).symm⟩
  rintro ⟨s,m,rfl⟩
  let t : unitInterval := ⟨s,Ioo_subset_Icc_self m⟩
  rw [← show C.ray i t = _ from C.along _ _]
  refine ⟨mem_range_self _,?_⟩
  rintro (e|e)
  · have h : t.val • C.aim i = 0 := (C.emb _).injective e
    exact m.1.ne (by change 0 = t.val; rw [← C.radial,h,norm_zero])
  have n : t ≠ 1 := fun e => m.2.ne (congrArg Subtype.val e)
  exact C.out _ (C.tip n) ((show C.ray i t = p.mark i from e).symm ▸ mark_in i)

lemma at_radius (C : Caps p) (j) {s} (m : s ∈ Ioc (0:ℝ) 1) (z) :
    beam (C.k j) s z ∈ C.shadow ↔ z ∈ C.dots j := by
  rcases m.2.eq_or_lt with rfl|l
  · exact C.shadow_in (rim_inside _ (C.round _ _))
  have a : beam (C.k j) s z ∈ C.k j '' ball 0 1 :=
    ⟨_,mem_ball_zero_iff.mpr ((Paint.Radial.radial m.1.le z).trans_lt l),rfl⟩
  constructor
  · intro h
    obtain ⟨i,t,e⟩ := mem_iUnion.mp (h.resolve_left (fun k => C.out j a k.1))
    obtain rfl : post p i = j := by_contra fun n => disjoint_left.mp (C.apart n)
      (C.ray_in _ _) (e.symm ▸ image_mono ball_subset_closedBall a)
    have b : t.val = s := (C.radial i t).symm.trans
      ((congrArg Norm.norm ((C.emb _).injective e)).trans (Paint.Radial.radial m.1.le z))
    exact C.dots_iff.mpr ⟨i,rfl,(Paint.Radial.eq (C.emb _) (m.1.trans_eq b.symm) m.1
      ((C.along i t).symm.trans e)).2⟩
  intro h
  obtain ⟨i,rfl,rfl⟩ := C.dots_iff.mp h
  exact .inr (mem_iUnion.mpr ⟨i,⟨s,m.1.le,m.2⟩,C.along _ _⟩)

namespace Flare
variable {r : ℝ} (a : C.Flare r)
include a

lemma includes (j) : disk (C.k j) 1 ⊆ disk (C.k j) r := image_mono (closedBall_subset_closedBall a.lt.le)

lemma inU (j) {x} (h : x ∈ disk (C.k j) r) : x ∈ p.U ↔ x ∉ interior (disk (C.k j) 1) := by
  rw [Paint.Radial.inside (C.emb j) one_pos]
  refine ⟨fun m n => C.out _ n m,fun n => by_contra fun v => ?_⟩
  obtain ⟨i,m⟩ := mem_iUnion.mp (C.outside.symm.subset v)
  exact disjoint_left.mp (a.sep (show j ≠ i from fun e => n (e.symm ▸ m))) h
    (a.includes _ (image_mono ball_subset_closedBall m))

lemma spray (j) {x} (h : x ∈ disk (C.k j) r) :
    x ∈ C.shadow ↔ ∃ z ∈ C.dots j, x ∈ segment (C.k j) r z := by
  have band (t) (ht : t ∈ Icc 1 r) (z) : beam (C.k j) t z ∈ C.shadow ↔ z ∈ C.dots j := by
    have eq := Paint.Radial.radial (one_pos.le.trans ht.1) z
    have n : beam (C.k j) t z ∉ interior (disk (C.k j) 1) := by
      rw [Paint.Radial.inside (C.emb j) one_pos,Paint.Radial.point,(C.emb j).injective.mem_set_image,
        mem_ball_zero_iff,eq]; exact ht.1.not_gt
    have m := (a.inU j ⟨_,mem_closedBall_zero_iff.mpr (eq.trans_le ht.2),rfl⟩).mpr n
    exact (C.shadow_in m).trans (a.radial _ _ ht _)
  constructor
  · rintro (⟨m,t⟩|v)
    · have n := (a.inU j h).mp m
      obtain ⟨w,k,rfl⟩ := h
      rw [Paint.Radial.inside (C.emb j) one_pos,(C.emb j).injective.mem_set_image,mem_ball_zero_iff] at n
      have u : ‖w‖ ∈ Icc 1 r := ⟨le_of_not_gt n,mem_closedBall_zero_iff.mp k⟩
      obtain ⟨z,e⟩ := Paint.Radial.polar (one_pos.trans_le u.1) rfl
      have q : beam (C.k j) ‖w‖ z = C.k j w := congrArg _ e
      exact ⟨z,(a.radial _ _ u z).mp (q.symm ▸ t),_,⟨norm_nonneg _,u.2⟩,q⟩
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp v
    obtain rfl : post p i = j := by_contra fun n => disjoint_left.mp (a.sep n)
      (a.includes _ (C.ray_in _ _)) h
    exact ⟨_,C.dots_iff.mpr ⟨i,rfl,rfl⟩,_,⟨t.property.1,t.property.2.trans a.lt.le⟩,(C.along _ _).symm⟩
  rintro ⟨z,k,t,m,rfl⟩
  rcases le_total 1 t with l|l
  · exact (band t ⟨l,m.2⟩ z).mpr k
  obtain ⟨i,rfl,rfl⟩ := C.dots_iff.mp k
  exact .inr (mem_iUnion.mpr ⟨i,⟨t,m.1,l⟩,C.along _ _⟩)

#print axioms spray

end Flare
end Diao.Material.Caps
end
