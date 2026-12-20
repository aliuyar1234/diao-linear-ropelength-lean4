module

public import Diao.Pins
public import Diao.Annuli
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
Fill a cell on the indicated side of a parametrized boundary. The
polygon need not have straight sides in the target. A single omitted
point selects the side; connectedness then keeps the whole exterior out.
-/

@[expose] public section

open Function Set Topology Metric TauCeti

noncomputable section
namespace Diao.Paint

open Diagram (Grid)
open Surgery (Sphere)

variable {X : Type} [TopologicalSpace X] {A B : Set X}

theorem side (hA : IsPreconnected A) (hB : IsClosed B) (off : Disjoint A (frontier B))
    {x} (hx : x ∈ A) (out : x ∉ B) : Disjoint A B := by
  have sub : A ⊆ Bᶜ ∪ interior B := by
    intro y hy
    by_cases m : y ∈ B
    · exact Or.inr (by_contra fun n => disjoint_left.mp off hy ⟨subset_closure m,n⟩)
    exact Or.inl m
  rcases hA.subset_or_subset hB.isOpen_compl isOpen_interior
      (disjoint_compl_left.mono_right interior_subset) sub with c|c
  · exact disjoint_left.mpr fun _ h => c h
  exact (out (interior_subset (c hx))).elim

theorem sky (y : Sphere) : ∃ h : ℂ → Sphere, IsOpenEmbedding h ∧ range h = {y}ᶜ := by
  let m := (Plane.axes (ne_zero_of_mem_unit_sphere y)).symm.toHomeomorph
  have p := mem_sphere_zero_iff_norm.mp y.property
  exact ⟨_,(isOpenEmbedding_stereographic_symm p).comp m.isOpenEmbedding,
    (m.surjective.range_comp _).trans (range_stereographic_symm p y.property)⟩

private theorem lift_edge {C : Set Grid} (hC : IsJordanCurve C) {f : Grid → ℂ}
    (hc : ContinuousOn f C) (hi : InjOn f C) : ∃ H : Grid ≃ₜ ℂ, EqOn H f C := by
  let L := Complex.equivRealProdCLM.symm.toHomeomorph
  obtain ⟨φ⟩ := isJordanCurve_iff.mp hC
  let ψ := (sphereCircleHomeomorph 0 one_pos).trans φ.symm
  obtain ⟨g,hg,_⟩ := (ψ.trans (hC.isCompact.imageHomeomorph L.continuous.continuousOn
    L.injective.injOn)).exists_homeomorph_sphere_eq
  obtain ⟨h,hh,_⟩ := (ψ.trans (hC.isCompact.imageHomeomorph hc hi)).exists_homeomorph_sphere_eq
  refine ⟨L.trans (g.symm.trans h),fun x hx => ?_⟩
  obtain ⟨u,hu⟩ := ψ.surjective ⟨x,hx⟩
  have eg := hg u
  have eh := hh u
  simp only [Homeomorph.trans_apply,hu,IsCompact.imageHomeomorph_apply] at eg eh
  change h (g.symm (L x)) = f x
  rw [← eg,g.symm_apply_apply,eh]

variable {M : Set Grid} {f : Grid → Sphere} {U : Set Sphere}

theorem extend (hM : IsJordanCurve M) (hf : ContinuousOn f M) (hi : InjOn f M)
    {y : Sphere} (out : y ∉ f '' M) :
    ∃ j : Grid → Sphere, IsOpenEmbedding j ∧ EqOn j f M ∧ y ∉ range j := by
  obtain ⟨k,hk,range⟩ := sky y
  let g := invFun k ∘ f
  have eq (x) (hx : x ∈ M) : k (g x) = f x := invFun_eq (range.symm.subset
    (show f x ∉ {y} from fun h => out ⟨x,hx,h⟩))
  have cont : ContinuousOn g M := hk.continuousOn_iff.mpr (hf.congr eq)
  have inj : InjOn g M := fun _ a _ b e => hi a b ((eq _ a).symm.trans ((congrArg k e).trans (eq _ b)))
  obtain ⟨H,e⟩ := lift_edge hM cont inj
  refine ⟨k ∘ H,hk.comp H.isOpenEmbedding,fun x hx => ?_,?_⟩
  · rw [comp_apply,e hx,eq x hx]
  rw [H.surjective.range_comp,range]; simp

theorem inside (cm : IsCompact M) (cf : ContinuousOn f M) (hi : InjOn f M) :
    f '' interior M = interior (f '' M) ∧ f '' frontier M = frontier (f '' M) := by
  let e := cm.imageHomeomorph cf hi
  have h (x : Grid) (hx : x ∈ M) : f x ∈ interior (f '' M) ↔ x ∈ interior M := by
    have k := e.coe_apply_mem_interior_iff (E := Grid) (F := Surgery.Plane)
      (by simp [Grid,Surgery.Plane]) ⟨x,hx⟩
    simpa only [e,IsCompact.imageHomeomorph_apply] using k
  have int : f '' interior M = interior (f '' M) := by
    refine subset_antisymm (image_subset_iff.mpr fun x hx => (h x (interior_subset hx)).mpr hx) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (show y ∈ f '' M from interior_subset hy)
    exact ⟨x,(h _ hx).mp hy,rfl⟩
  refine ⟨int,?_⟩
  rw [frontier,cm.isClosed.closure_eq,hi.image_sdiff,inter_eq_self_of_subset_right interior_subset,
    int,frontier,(cm.image_of_continuousOn cf).isClosed.closure_eq]

theorem cell (cm : IsCompact M) (cv : Convex ℝ M) (ne : (interior M).Nonempty) :
    IsJordanCurve (frontier M) := by
  let L := Complex.equivRealProdCLM.symm
  have h : IsJordanCurve (frontier (L.toHomeomorph '' M)) := isJordanCurve_frontier_of_convex
    (s := L.toHomeomorph '' M) (cv.linear_image L.toLinearEquiv.toLinearMap)
    (by rw [← L.toHomeomorph.image_interior]; exact ne.image _)
    (cm.image L.continuous).isBounded
  rw [← L.toHomeomorph.image_frontier] at h
  exact h.of_image (cm.of_isClosed_subset isClosed_frontier cm.isClosed.frontier_subset)
    L.toHomeomorph.continuous.continuousOn L.toHomeomorph.injective.injOn

theorem fill (cm : IsCompact M) (hM : IsJordanCurve (frontier M))
    (cf : ContinuousOn f (frontier M)) (hi : InjOn f (frontier M))
    (ext : IsConnected Uᶜ) (sub : MapsTo f (frontier M) U) :
    ∃ j : Grid → Sphere, IsOpenEmbedding j ∧ EqOn j f (frontier M) ∧ j '' M ⊆ U := by
  obtain ⟨y,hy⟩ := ext.1
  obtain ⟨j,emb,eq,out⟩ := extend hM cf hi (show y ∉ f '' frontier M from
    fun e => hy (mapsTo_iff_image_subset.mp sub e))
  have bd := (inside cm emb.continuous.continuousOn emb.injective.injOn).2
  rw [eq.image_eq] at bd
  have off : Disjoint Uᶜ (frontier (j '' M)) := by
    rw [← bd]; exact disjoint_compl_left.mono_right (mapsTo_iff_image_subset.mp sub)
  have dis := side ext.2 (cm.image emb.continuous).isClosed off hy (fun e => out (image_subset_range _ _ e))
  exact ⟨j,emb,eq,fun _ h => by_contra fun n => disjoint_left.mp dis n h⟩

theorem covers (cm : IsCompact M) (ne : (interior M).Nonempty) (cf : ContinuousOn f M)
    (hi : InjOn f M) (sub : f '' M ⊆ U) (con : IsPreconnected (interior U))
    (bd : f '' frontier M = frontier U) : f '' M = U := by
  obtain ⟨int,rim⟩ := inside cm cf hi
  have dis : Disjoint (interior U) (frontier (f '' M)) := by rw [← rim,bd]; exact disjoint_interior_frontier
  have incl : interior U ⊆ f '' M := by
    obtain ⟨p,hp⟩ := ne.image f
    rw [int] at hp
    intro x hx
    by_contra miss
    exact disjoint_left.mp (side con (cm.image_of_continuousOn cf).isClosed dis hx miss)
      (interior_mono sub hp) (interior_subset hp)
  refine subset_antisymm sub (fun x hx => ?_)
  by_cases k : x ∈ interior U
  · exact incl k
  exact image_mono (cm.isClosed.frontier_subset) (bd.symm.subset ⟨subset_closure hx,k⟩)

#print axioms fill
#print axioms covers

end Diao.Paint
end
