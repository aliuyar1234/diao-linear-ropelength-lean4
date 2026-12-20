module

public import Diao.Score

/-!
Reparametrize the annular extensions, continuously in both the outward
and transverse coordinates. This operation fixes the whole original
surface. It can be used before or after restricting a model to a chart.
-/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao.Flanges

open Rack

variable {X : Type} [TopologicalSpace X] {s : Gate → Set X} {K : Set X}

structure Deform (s : Gate → Set X) (K : Set X) where
  reindex : ∀ g, C((s g × Depth) × unitInterval,s g)
  bij : ∀ g u t, Bijective fun p => reindex g ((p,u),t)
  start : ∀ g p u, reindex g ((p,u),0) = p
  move : ∀ g p t, (reindex g ((p,center),t)).val ∈ K ↔ p.val ∈ K

namespace Deform

variable (d : Deform s K)

def motion (g) : C((s g × unitInterval) × Depth,Surface s) where
  toFun z := collar s g (d.reindex g ((z.1.1,z.2),z.1.2)) z.1.2
  continuous_toFun := (cont_collar s g).comp (((d.reindex g).continuous.comp
    ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)).prodMk continuous_fst.snd)

def arrows : C(Stock s,C(Depth,Surface s)) where
  toFun := Sum.elim (fun x => ContinuousMap.const _ (base s x)) (fun z => (d.motion z.1).curry z.2)
  continuous_toFun := by
    have c : Continuous (base s) := continuous_quot_mk.comp continuous_inl
    exact (show Continuous fun x => ContinuousMap.const Depth (base s x) from by fun_prop).sumElim
      (continuous_sigma_iff.mpr (fun i => (d.motion i).curry.continuous))

lemma agree (x y) (h : Weld s x y) : d.arrows x = d.arrows y := by
  cases h with
  | foot g p =>
    ext u : 1
    change base s _ = collar s _ (d.reindex g ((p,u),0)) 0
    rw [d.start,zero]

def turn : C(Surface s × Depth,Surface s × Depth) :=
  (ContinuousMap.uncurry ⟨Quot.lift d.arrows d.agree,
    continuous_quot_lift d.agree d.arrows.continuous⟩).prodMk ContinuousMap.snd

theorem keep (x u) : d.turn (base s x,u) = (base s x,u) := rfl

theorem twist (g p t u) : d.turn (collar s g p t,u) =
    (collar s g (d.reindex g ((p,u),t)) t,u) := rfl

private def undo (u : Depth) : Surface s → Surface s :=
  Quot.lift (Sum.elim (base s) (fun z => collar s z.1
    ((Equiv.ofBijective _ (d.bij z.1 u z.2.2)).symm z.2.1) z.2.2)) (by
      rintro _ _ ⟨g,p⟩
      have h : (Equiv.ofBijective _ (d.bij g u 0)).symm p = p :=
        (Equiv.symm_apply_eq _).mpr (d.start g p u).symm
      simp [h,zero])

theorem bijective : Bijective d.turn := by
  have left : LeftInverse (fun z => (d.undo z.2 z.1,z.2)) d.turn := by
    rintro ⟨x,u⟩
    induction x using Quot.inductionOn with | _ x =>
    rcases x with x|⟨g,p,t⟩
    · rfl
    exact Prod.ext (congrArg (fun q => collar s g q t)
      ((Equiv.ofBijective _ (d.bij g u t)).symm_apply_apply p)) rfl
  refine ⟨left.injective,?_⟩
  rintro ⟨x,u⟩
  induction x using Quot.inductionOn with | _ x =>
  rcases x with x|⟨g,p,t⟩
  · exact ⟨_,d.keep x u⟩
  obtain ⟨q,eq⟩ := (d.bij g u t).surjective p
  exact ⟨(collar s g q t,u),Prod.ext (congrArg (fun q => collar s g q t) eq) rfl⟩

theorem ink : d.turn ⁻¹' midset (extend s K) = midset (extend s K) := by
  ext ⟨x,u⟩
  induction x using Quot.inductionOn with | _ x =>
  rcases x with x|⟨g,p,t⟩
  · rfl
  change (collar s g p t,u) ∈ d.turn ⁻¹' _ ↔ _
  rw [mem_preimage,d.twist,in_midset,in_midset,extended,extended]
  refine and_congr_left fun eq => ?_
  subst u; exact d.move g p t

end Deform

#print axioms Deform.bijective
#print axioms Deform.ink

end Diao.Flanges
end
