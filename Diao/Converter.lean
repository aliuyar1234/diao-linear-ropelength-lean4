module

public import Diao.Travel

/-!
Window conversion for two arbitrary folded rims. Axial position runs
from zero to `10*S`. The terminal identifications are exact on every
fibre of both two-sided collars, not only at the marks.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Belt

variable {n : ℕ} {S s t a : ℝ} {p q : Fin n → ℝ × ℝ}

def depthAt (S : ℝ) (z : unitInterval) := 10*S*(z:ℝ)

structure Converts (S : ℝ) (f : Profile s p) (g : Profile t q) (F : Domain n → Space) : Prop where
  embedded : IsClosedEmbedding F
  size : ∀ x, ‖(F x 0,F x 1)‖ ≤ 2*S ∧ F x 2 = depthAt S x.2.2
  start : ∀ x ∈ Ico 0 (period n), ∀ w z : unitInterval, depthAt S z ≤ 2*S →
    F (x,w,z) = atLevel (band s p f.value x w) (depthAt S z)
  finish : ∀ x ∈ Ico 0 (period n), ∀ w z : unitInterval, 8*S ≤ depthAt S z →
    F (x,w,z) = atLevel (band t q g.value x w) (depthAt S z)
  traced : ∃ r : ℝ → Fin n → ℝ × ℝ, (∀ i j u, i ≠ j → 1/2 ≤ dist (r u i) (r u j)) ∧
    (∀ u v i, dist (r u i) (r v i) ≤ 64*|u-v|) ∧ (∀ u ≤ 2*S, r u = Square.marks s p) ∧
    (∀ u ≥ 8*S, r u = Square.marks t q) ∧ F '' tracks n = prism (Icc 0 (10*S)) r

theorem Converts.pipes {f : Profile s p} {g : Profile t q} {F : Domain n → Space}
    (h : Converts S f g F) : Pipes (F '' tracks n) := by
  obtain ⟨r,sep,speed,_,_,eq⟩ := h.traced
  rw [eq]
  exact .straight (fun u _ v _ => speed u v) (fun u _ i j => sep i j u)

private lemma enlarge (ha : 0 < a) (eq : a*s = S) (f : Profile s p) :
    ∃ u : Profile S (a • p), (∀ x w, a⁻¹ • band S (a • p) u.value x w = band s p f.value x w) ∧
      physical S (a⁻¹,a • p) = Square.marks s p := by
  subst S
  exact ⟨f.enlarge ha,band_scale ha f,funext fun i => by
    simp only [physical,Square.marks_scale ha,inv_smul_smul₀ ha.ne']⟩

private def warp (c : ℝ → ℝ) (x : Space) := atLevel (c (x 2) • (x 0,x 1)) (2*x 2)

private lemma warp_cont {c : ℝ → ℝ} (hc : Continuous c) : Continuous (warp c) := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [Prod.smul_mk,smul_eq_mul] <;> fun_prop

private lemma warp_inj {c : ℝ → ℝ} (hc : ∀ t, 0 < c t) : Injective (warp c) := by
  intro x y e
  have z : x 2 = y 2 := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (congrArg (· 2) e)
  have h : c (x 2) • (x 0,x 1) = c (y 2) • (y 0,y 1) :=
    Prod.ext (congrArg (· 0) e) (congrArg (· 1) e)
  rw [z] at h
  obtain ⟨l,r⟩ := Prod.mk.inj (smul_right_injective _ (hc _).ne' h)
  ext i
  fin_cases i
  exacts [l,r,z]

private lemma warp_at (c : ℝ → ℝ) (v : ℝ × ℝ) (u : ℝ) :
    warp c (atLevel v u) = atLevel (c u • v) (2*u) := rfl

private lemma warp_tracks (S : ℝ) (r : ℝ → Frame n) :
    warp (fun u => (r (2*u)).1) '' prism (Icc 0 (5*S)) (fun u => Square.marks S (r (2*u)).2) =
      prism (Icc 0 (10*S)) (fun u => physical S (r u)) := by
  simp only [prism,image_iUnion,image_image,warp_at]
  apply iUnion_congr
  intro i
  ext x
  constructor
  · rintro ⟨u,⟨lo,hi⟩,rfl⟩
    exact ⟨2*u,⟨by linarith,by linarith⟩,rfl⟩
  rintro ⟨u,⟨lo,hi⟩,rfl⟩
  exact ⟨u/2,⟨by linarith,by linarith⟩,by simp only [physical,mul_div_cancel₀ u (by norm_num : (2:ℝ) ≠ 0)]⟩

theorem convert (hs : 0 < s) (ht : 0 < t) (ls : s ≤ S) (lt : t ≤ S)
    {b c : Fin n → Bead} (l : Rows s b) (k : Rows t c)
    (f : Profile s (Rows.read b 1)) (g : Profile t (Rows.read c 1)) :
    ∃ F, Converts S f g F := by
  let _ : Fact (0 < period n) := ⟨pos _⟩
  have pos := hs.trans_le ls
  have A := div_mul_cancel₀ S hs.ne'
  have B := div_mul_cancel₀ S ht.ne'
  obtain ⟨u,hu,pu⟩ := enlarge (by positivity) A f
  obtain ⟨v,hv,pv⟩ := enlarge (by positivity) B g
  obtain ⟨_,j,cj,L,R,good,speed⟩ := Travel.between hs ht ((one_le_div hs).mpr ls)
    ((one_le_div ht).mpr lt) A B l k
  let r (x : ℝ) := j (x-2*S)
  let w (x : ℝ) := (r (2*x)).1
  have cr : Continuous r := cj.comp (continuous_id.sub continuous_const)
  have cw : Continuous w := (cr.comp (continuous_const.mul continuous_id)).fst
  have size (t) : w t ∈ Ioc (0:ℝ) 1 := (good _).1
  have order (t) : Rim S 0 (r (2*t)).2 := (good _).2.1
  have cont (i) : Continuous fun t => (r (2*t)).2 i :=
    (continuous_apply i).comp (cr.comp (continuous_const.mul continuous_id)).snd
  obtain ⟨F,hF,image⟩ := thicken pos u v order cont
    (fun t ht => congrArg Prod.snd (L (2*t-2*S) (by linarith)))
    (fun t ht => congrArg Prod.snd (R (2*t-2*S) (by linarith)))
  have eq (z) : 2 * level S z = depthAt S z := by unfold level depthAt; ring
  refine ⟨warp w ∘ F,((warp_cont cw).comp hF.embedded.continuous).isClosedEmbedding
    ((warp_inj (fun t => (size t).1)).comp hF.embedded.injective),?_,?_,?_,?_⟩
  · intro x
    change ‖w (F x 2) • (F x 0,F x 1)‖ ≤ 2*S ∧ 2*F x 2 = depthAt S x.2.2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (size _).1]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) (size _).2).trans (hF.size x).1,
      by rw [(hF.size x).2,eq]⟩
  · intro x hx w' z hz
    have lz : level S z ≤ S := by linarith [eq z]
    have hw : w (level S z) = (S/s)⁻¹ := congrArg Prod.fst (L (2*level S z-2*S) (by linarith))
    rw [comp_apply,hF.start x hx w' z lz,warp_at,hw,hu,eq]
  · intro x hx w' z hz
    have lz : 4*S ≤ level S z := by linarith [eq z]
    have hw : w (level S z) = (S/t)⁻¹ := congrArg Prod.fst (R (2*level S z-2*S) (by linarith))
    rw [comp_apply,hF.finish x hx w' z lz,warp_at,hw,hv,eq]
  refine ⟨fun x => physical S (r x),fun i j _ => (good _).2.2 i j,?_,?_,?_,?_⟩
  · intro u v i
    simpa only [sub_sub_sub_cancel_right] using speed (u-2*S) (v-2*S) i
  · intro x hx
    exact (congrArg (physical S) (L (x-2*S) (by linarith))).trans pu
  · intro x hx
    exact (congrArg (physical S) (R (x-2*S) (by linarith))).trans pv
  rw [image_comp,image]
  exact warp_tracks S r

#print axioms convert
#print axioms Converts.pipes

end Diao.Belt
end
