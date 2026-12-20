module

public import Diao.Strikes

/-! At a pole the same displacement makes every arm transverse.
In particular a tangent arm is transferred to the true side, without
adding a crossing between the two children. -/

@[expose] public section

open Function Set Filter Topology

noncomputable section
namespace Diao.Plot.Relief
open Surgery (Sphere)
open Diagram (Grid)

variable {A : Seam} {I : Type} {S : Strings I} {W : Set Sphere} {B : Adapted A S}
  (H : Relief B W) {u : Bool × I} {d y : ℝ} {w : Grid}

lemma shear_arm {p : Grid} (ang : H.h p.2 = |p.2-y|) :
    Adapted.arm y w (H.shear d p) ↔ Adapted.arm y (w.1+d*|w.2|,w.2) p := by
  simp only [Adapted.arm,shear,ang,Prod.ext_iff]
  refine exists_congr fun t => and_congr_right fun ht => and_congr_left fun e => ?_
  rw [e,add_sub_cancel_left,abs_mul,abs_of_pos ht]; constructor <;> intro h <;> linarith

lemma as_graph {b : Bool} {r s : ℝ} (pos : 0 < signed b r) (p : Grid) :
    Adapted.arm y (r,s) p ↔ 0 < signed b p.1 ∧ p.2 = y + s/r*p.1 := by
  have ne : r ≠ 0 := by rintro rfl; cases b <;> simp [signed] at pos
  constructor
  · rintro ⟨t,ht,rfl⟩
    constructor
    · cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] at * <;> nlinarith
    dsimp only
    rw [mul_comm t r,← mul_assoc,div_mul_cancel₀ _ ne,mul_comm]
  rintro ⟨h,e⟩
  refine ⟨p.1/r,?_,Prod.ext (div_mul_cancel₀ _ ne).symm ?_⟩
  · cases b
    · exact div_pos_of_neg_of_neg (neg_pos.mp h) (neg_pos.mp pos)
    exact div_pos h pos
  dsimp only; rw [e,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm s]

lemma tilted (n : w ≠ 0) : ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∃ b, (w.1 < 0 ↔ b = false) ∧ 0 < signed b (w.1+d*|w.2|) := by
  rcases lt_trichotomy w.1 0 with h|h|h
  · have c : Continuous (fun d => w.1+d*|w.2|) := by fun_prop
    have l : ∀ᶠ d in 𝓝 (0:ℝ), w.1+d*|w.2| < 0 :=
      c.continuousAt.eventually (eventually_lt_nhds (by simpa using h))
    exact (eventually_nhdsWithin_of_eventually_nhds l).mono fun _ k =>
      ⟨false,iff_of_true h rfl,neg_pos.mpr k⟩
  · have pos := abs_pos.mpr (show w.2 ≠ 0 from fun e => n (Prod.ext h e))
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact ⟨true,iff_of_false (by rw [h]; simp) (Ne.symm Bool.false_ne_true),
      by rw [h,zero_add]; exact mul_pos ht pos⟩
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact ⟨true,iff_of_false h.asymm (Ne.symm Bool.false_ne_true),
    add_pos_of_pos_of_nonneg h (mul_nonneg (le_of_lt ht) (abs_nonneg _))⟩

def EndGerm (F : Grid → Sphere) (K : Set Sphere) (y : ℝ) (b : Bool) :=
  ∃ v : ℝ, ∀ᶠ p in 𝓝 ((0,y) : Grid), F p ∈ K ↔ 0 < signed b p.1 ∧ p.2 = y+v*p.1

theorem deflect (hy : y ∈ Ioo (0:ℝ) 1) (eq : B.line (0,y) = S.foot u) (m : S.foot u ∈ W) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ b, (S.middle u.2 ⊆ A.side false ↔ b = false) ∧
      EndGerm (H.line d) (S.middle u.2) y b := by
  obtain ⟨w,n,a,ev⟩ := B.linear hy eq
  have p : B.line (0,y) ∈ W := eq.symm ▸ m
  filter_upwards [tilted n] with d sign
  obtain ⟨b,l,h⟩ := sign
  refine ⟨b,a.symm.trans l,w.2/(w.1+d*|w.2|),?_⟩
  filter_upwards [(H.cont_shear d).continuousAt.eventually (by rw [H.at_pole _ p]; exact ev),
    continuous_snd.continuousAt.eventually (H.angle y p)] with q e ang
  exact e.trans ((H.shear_arm ang).trans (as_graph h _))

theorem poles [Finite I] : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ u, S.foot u ∈ A.J ∩ W →
    ∃ y ∈ Ioo (0:ℝ) 1, H.line d (0,y) = S.foot u ∧
    ∃ b, (S.middle u.2 ⊆ A.side false ↔ b = false) ∧ EndGerm (H.line d) (S.middle u.2) y b := by
  refine eventually_all.mpr fun u => ?_
  by_cases m : S.foot u ∈ A.J ∩ W
  · obtain ⟨y,hy,eq⟩ := B.coord (S.foot_mem _) m.1
    filter_upwards [H.deflect hy eq m.2] with d e _
    exact ⟨y,hy,by rw [line,comp_apply,H.at_pole _ (eq.symm ▸ m.2),eq],e⟩
  exact Eventually.of_forall fun _ l => (m l).elim

#print axioms poles

end Diao.Plot.Relief
end
