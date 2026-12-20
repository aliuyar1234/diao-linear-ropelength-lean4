module

public import Diao.Puncture

/-!
An edge is an arc that can be completed to a Jordan curve. The
completion is auxiliary and may meet any other part of the drawing.
Schoenflies gives a plane chart taking a straight segment to this edge.
-/

@[expose] public section

open Set Function Topology TauCeti

noncomputable section
namespace Diao.Plot

open Surgery (Sphere)
open Diagram (Grid)

def Edge (x y : Sphere) (L : Set Sphere) :=
  ∃ a b : Path x y, Injective a ∧ Injective b ∧ range a ∩ range b = {x,y} ∧ range a = L

namespace Edge

variable {x y : Sphere} {L : Set Sphere}

theorem rev (h : Edge x y L) : Edge y x L := by
  obtain ⟨a,b,i,j,p,rfl⟩ := h
  exact ⟨a.symm,b.symm,Path.injective_symm_iff.mpr i,Path.injective_symm_iff.mpr j,
    by rw [a.symm_range,b.symm_range,p,pair_comm],a.symm_range⟩

def base : Path ((0,0) : Grid) (1,0) where
  toFun t := (t,0)
  continuous_toFun := continuous_subtypeVal.prodMk continuous_const
  source' := rfl
  target' := rfl

private def arch : Path ((0,0) : Grid) (1,0) where
  toFun t := (t,t.val*(1-t.val))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma ends (t : unitInterval) (h : t.val*(1-t.val) = 0) : t = 0 ∨ t = 1 := by
  rcases mul_eq_zero.mp h with a|a
  · exact .inl (Subtype.ext a)
  exact .inr (Subtype.ext (sub_eq_zero.mp a).symm)

private lemma lens : IsJordanCurve (range base ∪ range arch) := by
  refine isJordanCurve_range_union_range_of_inter_eq_pair
    (fun _ _ e => Subtype.ext (Prod.mk.inj e).1) (fun _ _ e => Subtype.ext (Prod.mk.inj e).1) ?_
  refine subset_antisymm ?_ (pair_subset_iff.mpr ⟨⟨base.source_mem_range,arch.source_mem_range⟩,
    ⟨base.target_mem_range,arch.target_mem_range⟩⟩)
  rintro _ ⟨⟨s,p⟩,t,rfl⟩
  rcases ends t (Prod.mk.inj p.symm).2 with rfl|rfl <;> simp

theorem chart (h : Edge x y L) : ∃ f : Grid → Sphere, IsOpenEmbedding f ∧
    f (0,0) = x ∧ f (1,0) = y ∧ range (f ∘ base) = L := by
  classical
  obtain ⟨a,b,i,j,p,rfl⟩ := h
  let u (z : Grid) := if z.2 = 0 then a.extend z.1 else b.extend z.1
  have l (t : unitInterval) : u (base t) = a t := by
    exact (ite_eq_left (rfl : (base t).2 = 0)).trans (a.extend_apply t.property)
  have r (t : unitInterval) : u (arch t) = b t := by
    unfold u
    split_ifs with e
    · erw [a.extend_apply t.property]
      rcases ends t e with rfl|rfl <;> simp
    exact b.extend_apply t.property
  have cu : ContinuousOn u (range base ∪ range arch) := by
    rw [continuousOn_union_iff_of_isClosed (isCompact_range base.continuous).isClosed
      (isCompact_range arch.continuous).isClosed]
    constructor
    · apply (a.continuous_extend.comp continuous_fst).continuousOn.congr
      rintro _ ⟨t,rfl⟩; exact (l t).trans (a.extend_apply t.property).symm
    apply (b.continuous_extend.comp continuous_fst).continuousOn.congr
    rintro _ ⟨t,rfl⟩; exact (r t).trans (b.extend_apply t.property).symm
  have both (s t) (e : a s = b t) : base s = arch t := by
    have m := p.subset (show a s ∈ range a ∩ range b from ⟨mem_range_self _,t,e.symm⟩)
    rcases m with ex|ey
    · rw [i (ex.trans a.source.symm),j (e.symm.trans (ex.trans b.source.symm)),base.source,arch.source]
    rw [i (ey.trans a.target.symm),j (e.symm.trans (ey.trans b.target.symm)),base.target,arch.target]
  have inj : InjOn u (range base ∪ range arch) := by
    rintro _ (⟨t,rfl⟩|⟨t,rfl⟩) _ (⟨s,rfl⟩|⟨s,rfl⟩) e <;> simp only [l,r] at e
    · rw [i e]
    · exact both _ _ e
    · exact (both _ _ e.symm).symm
    rw [j e]
  obtain ⟨z,out⟩ := outside (lens.image cu inj)
  obtain ⟨f,emb,agree,_⟩ := Paint.extend lens cu inj out
  have eq : f ∘ base = a := funext fun t =>
    (agree (Or.inl (mem_range_self t))).trans (l t)
  exact ⟨f,emb,(congrFun eq 0).trans a.source,(congrFun eq 1).trans a.target,congrArg range eq⟩

#print axioms chart

end Edge
end Diao.Plot
end
