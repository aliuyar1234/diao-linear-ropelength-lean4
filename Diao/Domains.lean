module

public import Diao.Reshape

/-! Combine finitely many disjointly supported moves. Thicken a finite
disjoint family of closed chart disks without losing disjointness. -/

@[expose] public section

open Set Function Topology Metric Filter
open scoped Pointwise

noncomputable section
namespace Diao.Paint
open Surgery (Sphere)

variable {I : Type} [Finite I] {U : I → Set Sphere}

lemma stays {A : Set Sphere} {h : Sphere ≃ₜ Sphere} (fix : EqOn h id Aᶜ) (x) : h x ∈ A ↔ x ∈ A := by
  have t : h '' A = A := compl_injective ((h.image_compl A).symm.trans (fix.image_eq.trans (image_id _)))
  exact (congrArg (h x ∈ ·) t.symm).to_iff.trans h.injective.mem_set_image

theorem combine (sep : Pairwise fun i j => Disjoint (U i) (U j)) (h : I → Sphere ≃ₜ Sphere)
    (fix : ∀ i, EqOn (h i) id (U i)ᶜ) :
    ∃ H : Sphere ≃ₜ Sphere, EqOn H id (⋃ i, U i)ᶜ ∧ ∀ i, EqOn H (h i) (U i) := by
  have build (s : Set I) (f : s.Finite) : ∃ H : Sphere ≃ₜ Sphere, EqOn H id (⋃ i ∈ s, U i)ᶜ ∧
      ∀ i ∈ s, EqOn H (h i) (U i) := by
    induction s,f using Set.Finite.induction_on with
    | empty => exact ⟨Homeomorph.refl _,fun _ _ => rfl,by simp⟩
    | @insert i s ni _ ih =>
      obtain ⟨e,a,b⟩ := ih
      rw [biUnion_insert]
      refine ⟨e.trans (h i),fun x hx => ?_,fun j m x hx => ?_⟩
      · rw [Homeomorph.trans_apply,a (show x ∈ (⋃ i ∈ s, U i)ᶜ from fun v => hx (.inr v))]
        exact fix i (show x ∈ (U i)ᶜ from fun v => hx (.inl v))
      rw [Homeomorph.trans_apply]
      rcases m with rfl|m
      · exact congrArg (h j) (a (by
          rintro v; obtain ⟨l,n,w⟩ := mem_iUnion₂.mp v
          exact disjoint_left.mp (sep (show j ≠ l from fun k => ni (k.symm ▸ n))) hx w))
      rw [b j m hx]
      exact fix i (show h j x ∈ (U i)ᶜ from disjoint_left.mp
        (sep (show j ≠ i from fun k => ni (k ▸ m))) ((stays (fix j) x).mpr hx))
  obtain ⟨H,a,b⟩ := build univ finite_univ
  rw [biUnion_univ] at a
  exact ⟨H,a,fun i => b i trivial⟩

namespace Radial

lemma enlarge_pair {k l : ℂ → Sphere} (a : Continuous k) (b : Continuous l)
    (d : Disjoint (disk k 1) (disk l 1)) : ∀ᶠ r in 𝓝 (1:ℝ), Disjoint (disk k r) (disk l r) := by
  let C := closedBall (0:ℂ) 1
  have avoid : ∀ᶠ r in 𝓝 (1:ℝ), ∀ p ∈ C ×ˢ C, k (r • p.1) ≠ l (r • p.2) := by
    apply Plot.uniform ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    intro p m
    have f : Continuous (fun q : ℝ × ℂ × ℂ => k (q.1 • q.2.1)) := by fun_prop
    have g : Continuous (fun q : ℝ × ℂ × ℂ => l (q.1 • q.2.2)) := by fun_prop
    exact (isOpen_ne_fun f g).eventually_mem (by
      simp only [mem_ofPred_eq,one_smul]
      exact fun e => disjoint_left.mp d (mem_image_of_mem _ m.1) ⟨_,m.2,e.symm⟩)
  filter_upwards [eventually_gt_nhds one_pos,avoid] with r hr h
  rw [disk,disk,← smul_unitClosedBall_of_nonneg hr.le,disjoint_left]
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,e⟩
  exact h (x,y) ⟨hx,hy⟩ e.symm

end Radial

#print axioms combine
#print axioms Radial.enlarge_pair

end Diao.Paint
end
