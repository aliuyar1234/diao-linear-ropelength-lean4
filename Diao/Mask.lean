module

public import Diao.Spray

/-! Read the enlarged material back on the original projection sphere.
All windows are handled by one homeomorphism fixed on a prescribed
closed subset of the interior. -/

@[expose] public section

open Set Function Topology Metric

noncomputable section
namespace Diao.Material.Caps
open Surgery (Sphere)
open Paint.Radial (disk Aperture Single segment)

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {A : Fin p.h → Set Sphere}

def visible (A : Fin p.h → Set Sphere) := (⋃ j, interior (A j))ᶜ

structure Mask (C : Caps p) (A : Fin p.h → Set Sphere) : Prop where
  fit : ∀ j, Aperture (C.k j) 1 (A j)
  solo : ∀ j z, z ∈ C.dots j → Single (C.k j) (A j) z

structure Scan (C : Caps p) (A : Fin p.h → Set Sphere) where
  H : Sphere ≃ₜ Sphere
  holes : ∀ j, H '' disk (C.k j) 1 = A j
  reads : ∀ x ∈ p.U, H x ∈ C.shadow ↔ x ∈ D.upper '' D.knot

namespace Scan
variable (s : C.Scan A)

lemma cover : s.H '' p.U = visible A := by
  rw [← compl_compl p.U,s.H.image_compl,← C.outside,image_iUnion,visible]
  congr 1
  refine iUnion_congr fun j => ?_
  rw [← Paint.Radial.inside (C.emb j) one_pos,s.H.image_interior,s.holes]

lemma rim (j) : s.H '' p.rim j = frontier (A j) := by rw [← C.border,s.H.image_frontier,s.holes]

lemma back {x} (h : x ∈ visible A) : s.H.symm x ∈ p.U :=
  (mem_image_iff_of_inverse s.H.left_inv s.H.right_inv).mp (s.cover.symm.subset h)

lemma ink {x} (h : x ∈ visible A) : s.H.symm x ∈ D.upper '' D.knot ↔ x ∈ C.shadow := by
  rw [← s.reads _ (s.back h),s.H.apply_symm_apply]

end Scan

namespace Mask
variable (m : C.Mask A)
include m

lemma small (j) : A j ⊆ disk (C.k j) 1 := (m.fit j).small.trans (image_mono ball_subset_closedBall)

lemma sep : Pairwise (fun i j => Disjoint (A i) (A j)) := fun i j n =>
  (C.apart n).mono (m.small i) (m.small j)

lemma off (j) : frontier (A j) ⊆ visible A := by
  intro x h v
  obtain ⟨i,t⟩ := mem_iUnion.mp v
  exact h.2 ((show i = j from by_contra fun n => disjoint_left.mp (m.sep n)
    (interior_subset t) ((m.fit j).closed.frontier_subset h)) ▸ t)

theorem scan (collar : C.Collared) {K : Set Sphere} (cl : IsClosed K) (sub : K ⊆ interior p.U) :
    ∃ s : C.Scan A, EqOn s.H id K := by
  obtain ⟨r,f,miss⟩ := C.flare collar cl sub
  have pos := one_pos.trans f.lt
  let U := fun i => disk (C.k i) r
  have more (j) : Aperture (C.k j) r (A j) :=
    { m.fit j with small := (m.fit j).small.trans (image_mono (ball_subset_ball f.lt.le)) }
  choose h fix holes lines using fun j => Paint.Radial.reshape (C.emb j) pos
    (.round (C.emb j) one_pos f.lt) (more j) (C.dots_finite j)
    (fun z k => ⟨Aperture.single (C.emb j) one_pos z,m.solo j z k⟩)
  have stay (i) : EqOn (h i) id (U i)ᶜ := (fix i).mono (compl_subset_compl.mpr interior_subset)
  obtain ⟨H,out,agree⟩ := Paint.combine f.sep h stay
  have hit (i) : H '' disk (C.k i) 1 = A i := ((agree i).mono (f.includes i)).image_eq.trans (holes i)
  refine ⟨⟨H,hit,?_⟩,?_⟩
  · intro x hx
    rw [← C.shadow_in hx]
    by_cases n : x ∈ ⋃ i, U i
    · obtain ⟨j,k⟩ := mem_iUnion.mp n
      have inner : h j x ∉ interior (A j) := by
        rw [← holes,← (h j).image_interior,(h j).injective.mem_set_image]
        exact (f.inU j k).mp hx
      rw [agree j k,f.spray j ((Paint.stays (stay j) x).mpr k),f.spray j k]
      refine exists_congr fun z => and_congr_right fun hz => ?_
      have ok := congrArg (h j x ∈ ·) (lines j z hz)
      rw [(h j).injective.mem_set_image,mem_sdiff,mem_sdiff,and_iff_left ((f.inU j k).mp hx),
        and_iff_left inner] at ok
      exact ok.symm.to_iff
    rw [out n]; rfl
  intro x hx
  exact out (by rintro v; obtain ⟨j,hj⟩ := mem_iUnion.mp v; exact miss j hj hx)

#print axioms scan

end Mask
end Diao.Material.Caps
end
