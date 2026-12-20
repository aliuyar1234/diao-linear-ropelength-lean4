module

public import Diao.Length
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Knot representatives are subsets of ℝ³. Take the supremum over open
normal tubes and then the infimum of length divided by this supremum
over ambient-isotopic regular C¹,¹ parametrizations. Every such embedding
has a finite and strictly positive radius. The infimum below is used
only after exhibiting an element of the set of ratios.
-/

@[expose] public section

open Function Set Topology
open scoped InnerProductSpace

noncomputable section
namespace Diao

def Isotopic (K J : Set Space) : Prop :=
  ∃ H : unitInterval × Space ≃ₜ unitInterval × Space, (∀ q, (H q).1 = q.1) ∧
    (∀ x, H (0,x) = (0,x)) ∧ (fun x => (H (1,x)).2) '' K = J

theorem Isotopic.trans {K J N : Set Space} (h : Isotopic K J) (k : Isotopic J N) :
    Isotopic K N := by
  obtain ⟨H,ht,h₀,rfl⟩ := h
  obtain ⟨G,gt,g₀,rfl⟩ := k
  refine ⟨H.trans G, fun q => (gt (H q)).trans (ht q), ?_, ?_⟩
  · intro x
    rw [Homeomorph.trans_apply, h₀, g₀]
  rw [image_image]
  apply congrArg (fun f : Space → Space => f '' K)
  funext x
  have ht' : H (1,x) = (1,(H (1,x)).2) := Prod.ext (ht _) rfl
  exact congrArg (fun p => (G p).2) ht'

variable {L ρ : ℝ} {f v : ℝ → Space}

def radii (fp : Periodic f L) (vp : Periodic v L) : Set ℝ :=
  {r | 0 < r ∧ IsEmbedding (fun z : {z : AddCircle L × Space //
    ‖z.2‖ < r ∧ ⟪vp.lift z.1,z.2⟫_ℝ = 0} => fp.lift z.val.1 + z.val.2)}

def thickness (fp : Periodic f L) (vp : Periodic v L) : ℝ := sSup (radii fp vp)

def ratios (K : Set Space) : Set ℝ :=
  {r | ∃ (L : ℝ) (f v : ℝ → Space) (fp : Periodic f L) (vp : Periodic v L),
    0 < L ∧ Isotopic K (range f) ∧ IsEmbedding (fp.lift : AddCircle L → Space) ∧
    (∀ x, HasDerivAt f (v x) x) ∧ (∃ c, LipschitzWith c v) ∧ (∀ x, v x ≠ 0) ∧
    r = (∫ s in (0:ℝ)..L, ‖v s‖) / thickness fp vp}

def Rop (K : Set Space) : ℝ := sInf (ratios K)

lemma closed_tube (hL : 0 < L) (fp : Periodic f L) (vp : Periodic v L)
    (hf : Continuous f) (hv : Continuous v)
    (inj : ∀ {s t : ℝ}, s ∈ Ico 0 L → t ∈ Ico 0 L → ∀ {u w : Space},
      ‖u‖ ≤ ρ → ‖w‖ ≤ ρ → ⟪v s,u⟫_ℝ = 0 → ⟪v t,w⟫_ℝ = 0 →
      f s + u = f t + w → s = t ∧ u = w) :
    IsClosedEmbedding (fun z : {z : AddCircle L × Space //
      ‖z.2‖ ≤ ρ ∧ ⟪vp.lift z.1,z.2⟫_ℝ = 0} => fp.lift z.val.1 + z.val.2) := by
  let _ : Fact (0 < L) := ⟨hL⟩
  let A : Set (AddCircle L × Space) := {z | ‖z.2‖ ≤ ρ ∧ ⟪vp.lift z.1,z.2⟫_ℝ = 0}
  have q := QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)
  have cf : Continuous (fp.lift : AddCircle L → Space) := q.continuous_iff.mpr hf
  have cv : Continuous (vp.lift : AddCircle L → Space) := q.continuous_iff.mpr hv
  have cl : IsClosed A := (isClosed_le continuous_snd.norm continuous_const).inter
    (isClosed_eq ((cv.comp continuous_fst).inner continuous_snd) continuous_const)
  have compact : IsCompact A := by
    apply (isCompact_univ.prod (isCompact_closedBall (0:Space) ρ)).of_isClosed_subset cl
    intro z hz
    exact ⟨mem_univ _, by simpa using hz.1⟩
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp compact
  have rep (x : AddCircle L) : ∃ t ∈ Ico (0:ℝ) L, (t : AddCircle L) = x := by
    refine ⟨(AddCircle.equivIco L 0 x).val, ?_, AddCircle.coe_equivIco⟩
    simpa using (AddCircle.equivIco L 0 x).property
  apply Continuous.isClosedEmbedding
  · exact (cf.comp continuous_subtypeVal.fst).add continuous_subtypeVal.snd
  rintro ⟨⟨s,u⟩,hu,hp⟩ ⟨⟨t,w⟩,hw,hq⟩ eq
  obtain ⟨s,hs,rfl⟩ := rep s
  obtain ⟨t,ht,rfl⟩ := rep t
  obtain ⟨rfl,rfl⟩ := inj hs ht hu hw hp hq eq
  rfl

/-- At a point farthest from `f 0` the chord to `f 0` is normal. Any open
tube of larger radius would cover `f 0` twice. -/
theorem radii_bounded (fp : Periodic f L) (vp : Periodic v L)
    (hL : 0 < L) (hd : ∀ x, HasDerivAt f (v x) x) (h₀ : v 0 ≠ 0) :
    BddAbove (radii fp vp) := by
  have hf := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  let g (x : ℝ) := ‖f x - f 0‖ ^ 2
  have hg : Continuous g := (hf.sub continuous_const).norm.pow 2
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hg.continuousOn
  have hmax (x : ℝ) : g x ≤ g t := by
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hL x 0
    rw [zero_add] at hk
    have h : g (x - k • L) ≤ g t := ht (Ico_subset_Icc_self hk)
    unfold g at h ⊢
    rwa [(fp.zsmul k).sub_eq] at h
  have hl : IsLocalMax g t := Filter.Eventually.of_forall hmax
  have crit := hl.hasDerivAt_eq_zero ((hd t).sub_const (f 0)).norm_sq
  have hp : ⟪v t,f 0 - f t⟫_ℝ = 0 := by
    rw [← neg_sub, inner_neg_right, real_inner_comm]
    linarith
  refine ⟨‖f 0 - f t‖, ?_⟩
  rintro r ⟨hr,emb⟩
  by_contra! big
  let T := {z : AddCircle L × Space // ‖z.2‖ < r ∧ ⟪vp.lift z.1,z.2⟫_ℝ = 0}
  let a : T := ⟨((t : AddCircle L),f 0 - f t),big,hp⟩
  let b : T := ⟨(((0:ℝ) : AddCircle L),0),by simpa using hr,inner_zero_right _⟩
  have e : a = b := emb.injective (show f t + (f 0 - f t) = f 0 + 0 by simp)
  have ht0 : f 0 - f t = 0 := congrArg (fun z : T => z.val.2) e
  have eq : f = fun _ => f 0 := by
    funext x
    have h := hmax x
    simp only [g, ← sub_eq_zero.mp ht0, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (f x - f 0)]))
  have h := hd 0
  rw [eq] at h
  exact h₀ (h.unique (hasDerivAt_const 0 (f 0)))

private lemma le_thickness (fp : Periodic f L) (vp : Periodic v L)
    (hL : 0 < L) (hd : ∀ x, HasDerivAt f (v x) x) (h₀ : v 0 ≠ 0) (hr : 0 < ρ)
    (ht : IsClosedEmbedding (fun z : {z : AddCircle L × Space //
      ‖z.2‖ ≤ ρ ∧ ⟪vp.lift z.1,z.2⟫_ℝ = 0} => fp.lift z.val.1 + z.val.2)) :
    ρ ≤ thickness fp vp := by
  let C : Set (AddCircle L × Space) := {z | ‖z.2‖ ≤ ρ ∧ ⟪vp.lift z.1,z.2⟫_ℝ = 0}
  let U : Set (AddCircle L × Space) := {z | ‖z.2‖ < ρ ∧ ⟪vp.lift z.1,z.2⟫_ℝ = 0}
  have sub : U ⊆ C := fun _ h => ⟨h.1.le,h.2⟩
  exact le_csSup (radii_bounded fp vp hL hd h₀) ⟨hr,ht.isEmbedding.comp (IsEmbedding.inclusion sub)⟩

private lemma far_chords (fp : Periodic f L) (hL : 0 < L) (hf : Continuous f)
    (emb : IsEmbedding (fp.lift : AddCircle L → Space)) {η : ℝ} (hη : 0 < η) (hmax : η ≤ L/2) :
    ∃ b > (0:ℝ), ∀ x y, x ∈ Ico 0 L → η ≤ y-x → y-x ≤ L/2 → b ≤ ‖f y - f x‖ := by
  let _ : Fact (0 < L) := ⟨hL⟩
  let g (p : ℝ × ℝ) := ‖f (p.1 + p.2) - f p.1‖
  have hg : Continuous g :=
    ((hf.comp (continuous_fst.add continuous_snd)).sub (hf.comp continuous_fst)).norm
  obtain ⟨⟨x,d⟩,⟨_,hd⟩,hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ((nonempty_Icc.mpr hL.le).prod (nonempty_Icc.mpr hmax)) hg.continuousOn
  have hd' : d ∈ Icc η (L/2) := hd
  refine ⟨g (x,d),norm_pos_iff.mpr (sub_ne_zero.mpr ?_),?_⟩
  · intro he
    have eq : ((x+d : ℝ) : AddCircle L) = (x : AddCircle L) := emb.injective he
    have hs : x ∈ Ico x (x+L) := ⟨le_rfl,by linarith⟩
    have ht : x+d ∈ Ico x (x+L) := ⟨by linarith [hd'.1],by linarith [hd'.2]⟩
    linarith only [(AddCircle.coe_eq_coe_iff_of_mem_Ico ht hs).mp eq, hη, hd'.1]
  intro s t hs lo hi
  have h := hmin (show (s,t-s) ∈ Icc 0 L ×ˢ Icc η (L/2) from ⟨Ico_subset_Icc_self hs,lo,hi⟩)
  change g (x,d) ≤ g (s,t-s) at h
  simpa only [g,add_sub_cancel] using h

/-- No extra positive-thickness assumption is imposed on the class in `ratios`.
The minimum speed gives local lower chords; compactness handles the rest. -/
theorem thickness_pos (fp : Periodic f L) (vp : Periodic v L) (hL : 0 < L)
    (emb : IsEmbedding (fp.lift : AddCircle L → Space)) (hd : ∀ x, HasDerivAt f (v x) x)
    (hl : ∃ c, LipschitzWith c v) (hreg : ∀ x, v x ≠ 0) : 0 < thickness fp vp := by
  obtain ⟨c,lip⟩ := hl
  let K := (c:ℝ) + 1
  have hK : 0 < K := by unfold K; positivity
  have bound (s t) : ‖v s - v t‖ ≤ K*|s-t| := by
    rw [← dist_eq_norm, ← Real.dist_eq]
    exact (lip.dist_le_mul s t).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le)
    lip.continuous.norm.continuousOn
  let a := ‖v z‖/2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr (hreg z))
  let η := min (a/K) (L/2)
  have hf := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨b,hb,far⟩ := far_chords fp hL hf emb (show 0 < η by unfold η; positivity) (min_le_right _ _)
  let r := min (b/4) (a^2/(2*K))
  have hr : 0 < r := by unfold r; positivity
  have hdiam : 2*r < b := by linarith only [hb, show r ≤ b/4 from min_le_left _ _]
  have hc : r*K < a^2 := by
    have h : r ≤ a^2/(2*K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h,sq_pos_of_pos ha]
  refine hr.trans_le (le_thickness fp vp hL hd (hreg 0) hr (closed_tube hL fp vp hf
    lip.continuous (fun hs ht => normal_injective fp vp hd lip.continuous bound ha hr hc ?_ hs ht)))
  intro s t hs hst hlen close
  have ht : t-s ≤ η := le_of_not_ge fun h => (close.trans_lt hdiam).not_ge (far s t hs h hlen)
  have hscale := (le_div_iff₀ hK).mp (ht.trans (min_le_left _ _))
  have hv : 2*a ≤ ‖v s‖ := by
    have h : ‖v z‖ ≤ ‖v s‖ := hz (Ico_subset_Icc_self hs)
    unfold a; linarith only [h]
  have h₀ := sub_nonneg.mpr hst.le
  have hrm := remainder_sum hst.le hd lip.continuous bound
  have htri := norm_le_norm_sub_add ((t-s) • v s) (f t - f s)
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg h₀] at htri
  linarith only [hrm, htri, norm_nonneg (f t - f s - (t-s) • v t),
    mul_le_mul_of_nonneg_right hscale h₀, mul_le_mul_of_nonneg_left hv h₀]

theorem rop_le_of_closed_tube {K : Set Space} (fp : Periodic f L) (vp : Periodic v L)
    (hL : 0 < L) (hd : ∀ x, HasDerivAt f (v x) x) (hl : ∃ c, LipschitzWith c v)
    (hreg : ∀ x, v x ≠ 0) (hk : Isotopic K (range f)) (hr : 0 < ρ)
    (ht : IsClosedEmbedding (fun z : {z : AddCircle L × Space //
      ‖z.2‖ ≤ ρ ∧ ⟪vp.lift z.1,z.2⟫_ℝ = 0} => fp.lift z.val.1 + z.val.2)) :
    (ratios K).Nonempty ∧ Rop K ≤ (∫ s in (0:ℝ)..L, ‖v s‖) / ρ := by
  let _ : Fact (0 < L) := ⟨hL⟩
  let C : Set (AddCircle L × Space) := {z | ‖z.2‖ ≤ ρ ∧ ⟪vp.lift z.1,z.2⟫_ℝ = 0}
  have bound := le_thickness fp vp hL hd (hreg 0) hr ht
  have emb : IsEmbedding (fp.lift : AddCircle L → Space) := by
    have cf : Continuous (fp.lift : AddCircle L → Space) :=
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
        (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt)
    apply (cf.isClosedEmbedding ?_).isEmbedding
    intro x y he
    let core (q : AddCircle L) : C := ⟨(q,0),by simpa using hr.le,inner_zero_right _⟩
    have eq : core x = core y := ht.injective (congrArg (· + (0:Space)) he)
    exact congrArg (fun z : C => z.val.1) eq
  have member : (∫ s in (0:ℝ)..L, ‖v s‖) / thickness fp vp ∈ ratios K :=
    ⟨L,f,v,fp,vp,hL,hk,emb,hd,hl,hreg,rfl⟩
  have hbot : BddBelow (ratios K) := by
    refine ⟨0, ?_⟩
    rintro x ⟨L,f,v,fp,vp,hL,_,hem,hd,hl,hreg,rfl⟩
    have hpos := thickness_pos fp vp hL hem hd hl hreg
    exact div_nonneg (intervalIntegral.integral_nonneg hL.le (fun _ _ => norm_nonneg _)) hpos.le
  refine ⟨⟨_,member⟩, (csInf_le hbot member).trans (div_le_div_of_nonneg_left ?_ hr bound)⟩
  exact intervalIntegral.integral_nonneg hL.le (fun _ _ => norm_nonneg _)

#print axioms radii_bounded
#print axioms thickness_pos
#print axioms rop_le_of_closed_tube

end Diao
end
