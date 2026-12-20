module

public import Diao.Transfer

/-!
Transport an entire bilateral section by translations. Its domain has the
same depth and labeling convention as `Sleeve`; it need not be round or
convex. Every sweep includes the whole annular section at either end.
-/

@[expose] public section

open Set hiding center
open Function Topology

noncomputable section
namespace Diao

open Rack

structure Patch (n : ℕ) (w : ℝ) where
  map : C(Label n × Depth,ℝ × ℝ)
  inj : Injective map
  bound : ∀ x, ‖map x‖ ≤ w
  gap : ∀ i j : Fin n, i ≠ j → 1/2 ≤ dist (map (label i,center)) (map (label j,center))

variable {n : ℕ} {w S d e : ℝ}

lemma continuous_level : Continuous (uncurry atLevel) := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i; fin_cases i <;> simp <;> fun_prop

lemma level_inj {p q : ℝ × ℝ} {s t : ℝ} (h : atLevel p s = atLevel q t) : p = q ∧ s = t :=
  ⟨Prod.ext (congrArg (fun x : Space => x 0) h) (congrArg (fun x : Space => x 1) h),
    congrArg (fun x : Space => x 2) h⟩

theorem Face.section_bound {R} (W : Face R S) (u : Depth) {q} (h : q ∈ W.sectionAt u) :
    ‖q‖ ≤ 2*S := by
  obtain ⟨s,_,rfl⟩ := h
  have big : (1:ℝ) ≤ R := by exact_mod_cast W.positive
  obtain ⟨a,b⟩ := W.bound W.positive s
  have hu : |W.relief s+(u:ℝ)| ≤ S/4 := abs_le.mpr
    ⟨by linarith [u.property.1,W.room],by linarith [u.property.2,W.room]⟩
  rw [Square.radius W.pos hu]; linarith [W.room,u.property.2]

def Sleeve.exit {W V : Window n} (U : Sleeve S W V) : Patch n (2*V.S) where
  map := ⟨fun x => (U.route (x.1,x.2,1) 0,U.route (x.1,x.2,1) 1),by
    have c := U.embedded.continuous
    fun_prop⟩
  inj := by
    rintro ⟨x,u⟩ ⟨y,v⟩ e
    have eq : U.route (x,u,1) = U.route (y,v,1) := by
      rw [← from_level (U.route (x,u,1)),← from_level (U.route (y,v,1)),
        (U.size _).2,(U.size _).2]
      exact congrArg (fun p => atLevel p (Belt.depthAt S 1)) e
    have same := Prod.mk.inj (U.embedded.injective eq)
    exact Prod.ext same.1 (Prod.mk.inj same.2).1
  bound x := by
    obtain ⟨q,hq,e⟩ := (U.far x.2).subset (mem_range_self x.1)
    simp only [ContinuousMap.coe_mk,← e]
    exact V.face.section_bound x.2 hq
  gap i j ne := by
    simp only [ContinuousMap.coe_mk,U.leave]
    exact V.separation i j ne

theorem Sleeve.exit_at {W V : Window n} (U : Sleeve S W V) (x u) :
    U.route (x,u,1) = atLevel (U.exit.map (x,u)) (10*S) := by
  conv_lhs => rw [← from_level (U.route (x,u,1)),(U.size _).2]
  simp [Belt.depthAt,exit]

theorem Sleeve.exit_section {W V : Window n} (U : Sleeve S W V) (u) :
    range (fun x => U.exit.map (x,u)) = V.face.sectionAt u := by
  have eq := U.far u
  simp only [U.exit_at,range_comp' (fun p => atLevel p (10*S))] at eq
  exact (show Injective (fun p => atLevel p (10*S)) from fun _ _ h => (level_inj h).1).image_injective eq

def mix (d e : ℝ) (t : unitInterval) := d+(e-d)*(t:ℝ)

lemma mix_inj (h : d < e) : Injective (mix d e) := fun _ _ eq =>
  Subtype.ext (mul_left_cancel₀ (sub_pos.mpr h).ne' (add_left_cancel eq))

lemma mix_range (h : d < e) : range (mix d e) = Icc d e := by
  have p := sub_pos.mpr h
  ext v
  constructor
  · rintro ⟨t,rfl⟩
    unfold mix
    exact ⟨by linarith [mul_nonneg p.le t.property.1],by linarith [mul_le_of_le_one_right p.le t.property.2]⟩
  rintro ⟨a,b⟩
  exact ⟨⟨(v-d)/(e-d),div_nonneg (sub_nonneg.mpr a) p.le,(div_le_one p).mpr (by linarith)⟩,
    by simp [mix,mul_div_cancel₀ _ p.ne']⟩

namespace Patch

variable (P : Patch n w) (f : ℝ → ℝ × ℝ)

def points (i : Fin n) := P.map (label i,center)

def sweep (d e : ℝ) (p : Course n) :=
  let t := mix d e p.2.2
  atLevel (f t + P.map (p.1,p.2.1)) t

theorem embedded (h : d < e) (hf : Pace f) : IsClosedEmbedding (P.sweep f d e) := by
  let _ : Fact (0 < Belt.period n) := ⟨Belt.pos n⟩
  have c : Continuous (fun p : Course n => mix d e p.2.2) := by unfold mix; fun_prop
  refine (continuous_level.comp (((hf.cont.comp c).add
    (P.map.continuous.comp (continuous_fst.prodMk continuous_snd.fst))).prodMk c)).isClosedEmbedding ?_
  rintro ⟨x,u,t⟩ ⟨y,v,s⟩ eq
  obtain ⟨same,z⟩ := level_inj eq
  obtain rfl : t = s := mix_inj h z
  have a : (x,u) = (y,v) := P.inj (add_left_cancel same)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj a; rfl

theorem sweep_range (h : d < e) : range (P.sweep f d e) =
    {p | ∃ t ∈ Icc d e, ∃ x, p = atLevel (f t + P.map x) t} := by
  ext p
  rw [← mix_range h]
  constructor
  · rintro ⟨⟨x,u,t⟩,rfl⟩; exact ⟨_,mem_range_self t,(x,u),rfl⟩
  rintro ⟨_,⟨t,rfl⟩,⟨x,u⟩,rfl⟩; exact ⟨(x,u,t),rfl⟩

theorem sweep_trace (h : d < e) : P.sweep f d e '' runs n =
    prism (Icc d e) (fun t i => f t + P.points i) := by
  rw [runs,image_iUnion,prism,← mix_range h]
  apply iUnion_congr
  intro i; rw [← range_comp,← range_comp]; rfl

theorem pipes (h : d < e) (hf : Pace f) : Pipes (P.sweep f d e '' runs n) := by
  rw [P.sweep_trace f h]
  exact .straight (fun s _ t _ i => by rw [dist_add_right]; exact hf s t)
    (fun t _ i j ne => by rw [dist_add_left]; exact P.gap i j ne)

theorem fix_level (h : d < e) (t : unitInterval) (p : Course n) :
    P.sweep f d e p 2 = mix d e t ↔ p.2.2 = t := (mix_inj h).eq_iff

end Patch

#print axioms Sleeve.exit_section
#print axioms Patch.embedded
#print axioms Patch.pipes

end Diao
end
