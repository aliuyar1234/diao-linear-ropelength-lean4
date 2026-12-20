module

public import Diao.Punch

/-! Choose the angular direction after pulling back to the material.
This reverses the order of the slots and all rates together, leaving
the two shores and every individual slot unchanged. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao
open Diagram (Grid)
open Surgery (Sphere)
open Plot (Phase Cylinder wrap)

namespace Signals
variable {J : Type} {q : ℕ} (P : Signals q J) {d r : ℝ} {f : Grid → Sphere} {U : Set Sphere}

def rev : Signals q J where
  mid := P.mid.trans (Equiv.subLeft 1).toEmbedding
  inner i := by
    change 1-P.mid i ∈ Ioo (0:ℝ) 1
    constructor <;> linarith [(P.inner i).1,(P.inner i).2]
  rate i b := Neg.neg '' P.rate i b
  fin i b := (P.fin _ _).image _
  ordinary i := by
    obtain ⟨v,h⟩ := P.ordinary i
    exact ⟨-v,fun b => by rw [h,image_singleton]⟩

lemma rev_mid i : P.rev.mid i = 1-P.mid i := rfl

lemma rev_box (j : J) : Bearing.mirror 1 '' P.rev.box d r j = P.box d r j := by
  ext z
  obtain ⟨z,rfl⟩ := (Bearing.mirror 1).surjective z
  rw [(Bearing.mirror 1).injective.mem_set_image,in_box,in_box,rev_mid]
  change _ ∧ _ ↔ |z.1| ≤ r ∧ |1-z.2-P.mid _| ≤ d
  rw [show 1-z.2-P.mid (.inr j) = -(z.2-(1-P.mid (.inr j))) by ring,abs_neg]

variable {P}

lemma Slim.rev (h : P.Slim d r) : P.rev.Slim d r := by
  refine ⟨h.width,h.pos,?_,?_,?_⟩
  · intro i; rw [rev_mid]; constructor <;> linarith [(h.bounds i).1,(h.bounds i).2]
  · intro i j k; rw [rev_mid,rev_mid] at k ⊢; linarith [h.gap j i (by linarith)]
  rintro i b _ ⟨v,m,rfl⟩ x hx
  rw [neg_mul,abs_neg]; exact h.tilt _ _ v m x hx

lemma Exact.rev (h : P.Exact r f U) : P.rev.Exact r (f ∘ Bearing.mirror 1) U := by
  intro x hx y hy b s ne
  have off (j : J) : (x,1-y) ≠ (0,P.mid (.inr j)) := by
    intro e; apply ne j; rw [rev_mid]
    exact Prod.ext (Prod.mk.inj e).1 (by linarith [(Prod.mk.inj e).2])
  change f (x,1-y) ∈ U ↔ _
  rw [h _ hx _ (by constructor <;> linarith [hy.1,hy.2]) b s off]
  constructor
  · rintro ⟨i,v,m,e⟩
    exact ⟨i,-v,mem_image_of_mem _ m,by rw [rev_mid,neg_mul]; linarith⟩
  rintro ⟨i,_,⟨v,m,rfl⟩,e⟩
  rw [rev_mid,neg_mul] at e; exact ⟨i,v,m,by linarith⟩

end Signals

namespace Material.Caps.Route.Slice

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} {R : C.Route q} {r : ℝ} (L : R.Slice r)

def spin (e : Phase ≃ₜ Phase) (z : Cylinder) := R.E.f (z.1,e z.2)

structure Frame where
  e : Phase ≃ₜ Phase
  P : Signals q R.Fork
  slim : P.Slim L.d r
  lines : P.Exact r (spin (R := R) e ∘ wrap) C.shadow
  split : ∀ j : R.Fork, L.A j = (spin (R := R) e ∘ wrap) '' P.box L.d r j
  count : ∀ j b, (P.rate (.inr j) b).ncard = (R.arms j b).ncard
  direct : Bearing.Direct (L.s.H.symm ∘ spin (R := R) e ∘ wrap)

theorem frame : Nonempty L.Frame := by
  by_cases h : Bearing.Direct (L.s.H.symm ∘ R.E.line)
  · exact ⟨Homeomorph.refl _,R.data,L.slim,L.lines,L.split,R.fork_count,h⟩
  have eq : (spin (R := R) (Homeomorph.neg _) ∘ wrap) = R.E.line ∘ Bearing.mirror 1 := by
    funext z
    refine congrArg R.E.f (Prod.ext rfl ?_)
    change -(z.2 : Phase) = ((1-z.2 : ℝ) : Phase)
    rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
  have m : Bearing.Map (L.s.H.symm ∘ R.E.line) :=
    Bearing.wrap_map one_pos (L.s.H.symm.isOpenEmbedding.comp R.E.emb)
  refine ⟨Homeomorph.neg _,R.data.rev,L.slim.rev,by rw [eq]; exact L.lines.rev,?_,?_,?_⟩
  · intro j; rw [eq,image_comp,R.data.rev_box]; exact L.split j
  · intro j b
    exact (ncard_image_of_injective _ neg_injective).trans (R.fork_count j b)
  rw [eq,← comp_assoc]; exact (m.mirror 1).mpr h

namespace Frame
variable {L} (V : L.Frame)

abbrev f := spin (R := R) V.e
abbrev line := V.f ∘ wrap
abbrev map := L.s.H.symm ∘ V.f
abbrev chart := V.map ∘ wrap

lemma emb : IsOpenEmbedding V.f := R.E.emb.comp ((Homeomorph.refl ℝ).prodCongr V.e).isOpenEmbedding
lemma open_map : IsOpenEmbedding V.map := L.s.H.symm.isOpenEmbedding.comp V.emb
lemma bearing : Bearing.Map V.chart := Bearing.wrap_map one_pos V.open_map

lemma band (s : ℝ) : V.f '' (Icc (-s) s ×ˢ univ) = R.E.band s := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z,m,rfl⟩; exact ⟨(z.1,V.e z.2),⟨m.1,trivial⟩,rfl⟩
  rintro _ ⟨z,m,rfl⟩
  exact ⟨(z.1,V.e.symm z.2),⟨m.1,trivial⟩,congrArg R.E.f (Prod.ext rfl (V.e.apply_symm_apply _))⟩

lemma angular {z w : Grid} (h : z.2 ∈ Ico (0:ℝ) 1) (k : w.2 ∈ Ico (0:ℝ) 1)
    (e : V.line z = V.line w) : z = w := by
  apply Plot.wrap_inj (a := 0) _ _ (V.emb.injective e) <;> simp_all only [zero_add]

end Frame
end Material.Caps.Route.Slice
end Diao
end
