module

public import Diao.Agreement

/-! Reflection changes the sign. A quarter turn preserves it, by
linear interpolation with the identity on the two moving points. -/

@[expose] public section

open Set Function Topology Filter

noncomputable section
namespace Diao.Bearing
open Diagram (Grid)
open Surgery (Sphere)

variable {f : Grid → Sphere}

lemma Map.change (m : Map f) (e : Grid ≃ₜ Grid) : Map (f ∘ e) := by
  refine ⟨m.cont.comp e.continuous,m.op.comp e.isOpenMap,fun p => ?_⟩
  obtain ⟨S,o,k,i⟩ := m.inj (e p)
  exact ⟨e ⁻¹' S,o.preimage e.continuous,k,i.comp e.injective.injOn (mapsTo_preimage _ _)⟩

private theorem controls (m : Map f) (e : Grid ≃ₜ Grid) :
    ∃ S p r, Patch (read ∘ f) S ∧ Run S (arc (e p) r) (arc (e p) (-r)) ∧
      Pair S (e ∘ arc p r) (e ∘ arc p (-r)) ∧
      (Direct f ↔ Up (chord (read ∘ f) (arc (e p) r) (arc (e p) (-r)))) ∧
      (Direct (f ∘ e) ↔ Up (chord (read ∘ f) (e ∘ arc p r) (e ∘ arc p (-r)))) := by
  have n := m.change e
  obtain ⟨p,h⟩ := (n.fiber.dense_compl ℝ).nonempty
  have a : f (e p) ≠ pole := h
  obtain ⟨S,o,k,_,_,H⟩ := m.patch a univ_mem
  obtain ⟨T,u,l,sub,_,K⟩ := n.patch (p := p) h (e.continuous.continuousAt.preimage_mem_nhds (o.mem_nhds k))
  obtain ⟨r,w,z⟩ := ((short (o.mem_nhds k)).and (short (u.mem_nhds l))).exists
  exact ⟨S,p,r,H,w,⟨e.continuous.comp z.left,e.continuous.comp z.right,fun t => sub (z.inL t),
    fun t => sub (z.inR t),congrArg e z.endL,congrArg e z.endR⟩,
    (m.direct a).trans (judge (o.mem_nhds k) H w),
    (n.direct (p := p) h).trans (judge (u.mem_nhds l) K z)⟩

def mirror (y : ℝ) := (Homeomorph.refl ℝ).prodCongr (Homeomorph.subLeft y)

theorem Map.mirror (m : Map f) (y : ℝ) : Direct (f ∘ Bearing.mirror y) ↔ ¬ Direct f := by
  let e := Bearing.mirror y
  obtain ⟨S,p,r,H,w,_,a,b⟩ := controls m e
  have rel (s t) : e (arc p s t) = arc (e p) s (unitInterval.symm t) := by
    change ((arc p s t).1,y-(arc p s t).2) = arc (p.1,y-p.2) s _
    ext <;> simp only [arc,unitInterval.coe_symm_eq] <;> ring
  obtain ⟨c,nz⟩ := w.valid H
  rw [a,b,← reverse c nz (w.anti _)]
  exact iff_of_eq (congrArg Up (funext fun t => by simp [comp_apply,chord,rel]))

def quarter : Grid ≃ₜ Grid := (Homeomorph.prodComm _ _).trans
  ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl _))

private lemma no_meet {u v : Time → Grid} {p : Time × Time} (h : u p.2 ≠ v p.2) :
    blend u (quarter ∘ u) p ≠ blend v (quarter ∘ v) p := by
  intro e
  let s := p.1.val
  have pos : (1-s)^2 + s^2 ≠ 0 := by nlinarith [sq_nonneg (s-1/2)]
  have x : (1-s)*(u p.2).1+s*(-(u p.2).2) = (1-s)*(v p.2).1+s*(-(v p.2).2) := congrArg Prod.fst e
  have y : (1-s)*(u p.2).2+s*(u p.2).1 = (1-s)*(v p.2).2+s*(v p.2).1 := congrArg Prod.snd e
  apply h
  refine Prod.ext (mul_left_cancel₀ pos ?_) (mul_left_cancel₀ pos ?_)
  · linear_combination (1-s)*x+s*y
  linear_combination (1-s)*y-s*x

theorem Map.rotate (m : Map f) : Direct (f ∘ quarter) ↔ Direct f := by
  obtain ⟨S,p,r,H,w,z,a,b⟩ := controls m quarter
  rw [a,b]
  refine (H.follow w.toPair z ?_).symm
  intro q
  have d (s t) : quarter (arc p s t) = quarter (arc (quarter p) s t) +
      (quarter p-quarter (quarter p)) := by
    have form (a) : quarter a = (-a.2,a.1) := rfl
    ext <;> simp only [form,arc,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> ring
  intro e
  apply no_meet (p := q) (w.ne q.2)
  simp only [blend,comp_apply,d r,d (-r),smul_add,← add_assoc,add_left_inj] at e
  exact e

theorem Map.swap (m : Map f) : Direct (f ∘ Prod.swap) ↔ ¬ Direct f := by
  have rel : Prod.swap (α := ℝ) (β := ℝ) = quarter ∘ Bearing.mirror 0 := by
    funext p; change (p.2,p.1) = (-(0-p.2),p.1); simp
  rw [rel,← comp_assoc,(m.change quarter).mirror,m.rotate]

def both (b : Bool) (p : Grid) : Grid := (signed b p.1,signed b p.2)

theorem Map.both (m : Map f) (b : Bool) :
    Map (f ∘ Bearing.both b) ∧ (Direct (f ∘ Bearing.both b) ↔ Direct f) := by
  cases b
  · have e : Bearing.both false = quarter ∘ quarter := by
      funext p; change (-p.1,-p.2) = (-p.1,-p.2); rfl
    rw [e,← comp_assoc]
    exact ⟨(m.change quarter).change quarter,(m.change quarter).rotate.trans m.rotate⟩
  exact ⟨m,Iff.rfl⟩

#print axioms Map.swap
#print axioms Map.both

end Diao.Bearing
end
