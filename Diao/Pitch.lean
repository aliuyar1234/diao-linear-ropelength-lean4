module

public import Diao.Melody
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-! Compare orientations by following a chord during a half turn.
It ends at its negative, so the change of argument cannot be zero.
Only its sign is used. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Bearing
open Complex

abbrev Time := ↥unitInterval

def Up (v : Time → ℂ) := ∃ l : Time → ℂ, Continuous l ∧
  (∀ t, exp (l t) = v t / v 0) ∧ l 0 = 0 ∧ 0 < (l 1).im

private theorem test {v l : Time → ℂ} (c : Continuous l) (eq : ∀ t, exp (l t) = v t / v 0)
    (z : l 0 = 0) : Up v ↔ 0 < (l 1).im := by
  refine ⟨?_,fun s => ⟨l,c,eq,z,s⟩⟩
  rintro ⟨g,h,k,a,b⟩
  have e := isCoveringMap_exp.eq_of_comp_eq h c
    (funext fun t => Subtype.ext ((k t).trans (eq t).symm)) 0 (a.trans z.symm)
  rwa [← e]

private theorem lift {v : Time → ℂ} (c : Continuous v) (nz : ∀ t, v t ≠ 0) :
    ∃ l : Time → ℂ, Continuous l ∧ (∀ t, exp (l t) = v t / v 0) ∧ l 0 = 0 := by
  let p : C(Time,{z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨_,div_ne_zero (nz t) (nz 0)⟩,(c.div_const _).subtype_mk _⟩
  let L := isCoveringMap_exp
  have e : p 0 = ⟨exp 0,exp_ne_zero _⟩ := Subtype.ext ((div_self (nz 0)).trans exp_zero.symm)
  exact ⟨_,(L.liftPath p 0 e).continuous,fun t => congrArg Subtype.val
    (congrFun (L.liftPath_lifts p 0 e) t),L.liftPath_zero ..⟩

theorem across {v : Time × Time → ℂ} (c : Continuous v) (nz : ∀ z, v z ≠ 0)
    (anti : ∀ s, v (s,1) = -v (s,0)) :
    Up (fun t => v (0,t)) ↔ Up (fun t => v (1,t)) := by
  let L := isCoveringMap_exp
  let H : C(Time × Time,{z : ℂ // z ≠ 0}) := ⟨fun p => ⟨_,div_ne_zero (nz p) (nz (p.1,0))⟩,
    (c.div (c.comp (continuous_fst.prodMk continuous_const)) (fun p => nz (p.1,0))).subtype_mk _⟩
  obtain ⟨l,cl,a,_⟩ := lift (c.comp (continuous_const.prodMk continuous_id)) (fun t => nz (0,t))
  let f : C(Time,ℂ) := ⟨l,cl⟩
  have start : ∀ t, H (0,t) = ⟨exp (f t),exp_ne_zero _⟩ := fun t => Subtype.ext (a t).symm
  let g := L.liftHomotopy H f start
  have act (s t) : exp (g (s,t)) = v (s,t) / v (s,0) :=
    congrArg Subtype.val (congrFun (L.liftHomotopy_lifts H f start) (s,t))
  have e (s) : Up (fun t => v (s,t)) ↔ 0 < (g (s,1)-g (s,0)).im := by
    refine test (l := fun t => g (s,t)-g (s,0))
      ((g.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const)
      (fun t => ?_) (sub_self _)
    rw [exp_sub,act,act,div_self (nz _),div_one]
  have k (s) : exp (g (s,1)-g (s,0)) = -1 := by
    rw [exp_sub,act,act,anti,neg_div,div_self (nz _),div_one]
  have u := L.const_of_comp (show Continuous (fun s => g (s,1)-g (s,0)) by fun_prop)
    (fun s t => Subtype.ext ((k s).trans (k t).symm)) 0 1
  rw [e,e,show g (0,1)-g (0,0) = _ from u]

theorem negate (v : Time → ℂ) : Up (fun t => -v t) ↔ Up v := by simp only [Up,neg_div_neg_eq]

theorem reverse {v : Time → ℂ} (c : Continuous v) (nz : ∀ t, v t ≠ 0) (anti : v 1 = -v 0) :
    Up (fun t => v (unitInterval.symm t)) ↔ ¬ Up v := by
  obtain ⟨l,cl,a,z⟩ := lift c nz
  have ne : (l 1).im ≠ 0 := by
    have k : exp (l 1) = -1 := by rw [a,anti,neg_div,div_self (nz _)]
    intro h
    have m := congrArg Complex.re k
    simp [exp_re,h] at m
    linarith [Real.exp_pos (l 1).re]
  rw [test cl a z,test (l := fun t => l (unitInterval.symm t)-l 1)
    ((cl.comp unitInterval.continuous_symm).sub continuous_const) (fun t => ?_)
    (by simp)]
  · simp only [unitInterval.symm_one,z,zero_sub,neg_im,neg_pos,not_lt]
    exact lt_iff_le_not_ge.trans (and_iff_left_of_imp fun m h => ne (m.antisymm h))
  rw [exp_sub,a,a,unitInterval.symm_zero,div_div_div_cancel_right₀ (nz _)]

#print axioms across
#print axioms reverse

end Diao.Bearing
end
