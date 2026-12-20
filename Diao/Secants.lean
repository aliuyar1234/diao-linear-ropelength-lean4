module

public import Diao.Arclength
public import Diao.Chart

/-!
Turn a setwise secant bound into charts on the periodic lift. Even though
the part of the knot in a ball need not be connected, all sufficiently
close visits must be in one short arc, by the intermediate value theorem
for its projection. The reduction in radius occurs *once*, after assembly.
-/

public section

open Function Set Topology Metric
open scoped InnerProductSpace

noncomputable section
namespace Diao

variable {K J : Set Space} {γ : ℝ → Space} {L a δ : ℝ}

theorem Tame.trace (ht : Tame K) : ∃ γ L, SimpleTrace γ L ∧ range γ = K := by
  obtain ⟨p,hp⟩ := ht
  obtain ⟨H,time,_,eq⟩ := hp.symm
  let g (x : Space) := (H (1,x)).2
  have cg : Continuous g := (H.continuous.comp (continuous_const.prodMk continuous_id)).snd
  have ig : Injective g := fun x y h => congrArg Prod.snd
    (H.injective (Prod.ext ((time (1,x)).trans (time (1,y)).symm) h))
  let P : ℝ := p.numVertices
  have pos : 0 < P := by unfold P; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  let _ : Fact (0 < (p.numVertices:ℝ)) := ⟨pos⟩
  refine ⟨g ∘ p.toPolygon.boundaryParam,P,⟨pos,cg.comp p.toPolygon.continuous_boundaryParam,
    fun x => congrArg g (p.toPolygon.periodic_boundaryParam x),?_⟩,?_⟩
  · intro x y lt hi e
    have h := p.isSimple.boundaryParam_eq_boundaryParam_iff.mp (ig e)
    exact lt.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show x ∈ Ico x (x+P) from ⟨le_rfl,by linarith⟩) ⟨lt.le,hi⟩).mp h)
  rw [range_comp,p.toPolygon.range_boundaryParam]
  exact eq

private lemma Directed.arclength {l r : ℝ} {e : Space} (dir : Directed γ l r a e)
    (ha : 0 < a) (unit : ∀ x y, variationOnFromTo γ univ x y = y-x)
    {u v : ℝ} (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) : a*(v-u) ≤ ⟪e,γ v - γ u⟫_ℝ := by
  have sub : Directed γ u v a e := fun x y h₁ h₂ h₃ => dir x y (hu.trans h₁) h₂ (h₃.trans hv)
  have nn := (mul_nonneg ha.le dist_nonneg).trans (dir u v hu huv hv)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (sub.variation ha huv)
  have eq := unit u v
  rw [variationOnFromTo.eq_of_le _ _ huv, univ_inter] at eq
  rwa [eq,ENNReal.toReal_ofReal (div_nonneg nn ha.le),le_div_iff₀ ha,mul_comm] at h

/-- A whole circle cannot project injectively to a line. -/
private lemma period_lower (h : SimpleTrace γ L) (hs : Secants (range γ) a δ) (ha : 0 < a)
    (short : ∀ x y, ‖γ x - γ y‖ ≤ |x-y|) : δ ≤ L := by
  by_contra! small
  have hp := h.pos
  obtain ⟨e,ax⟩ := hs (γ 0) (mem_range_self _)
  have here : MapsTo γ (Icc 0 L) (range γ ∩ ball (γ 0) δ) := by
    intro x hx
    refine ⟨mem_range_self x,?_⟩
    rw [mem_ball,dist_eq_norm]
    exact (short x 0).trans_lt (by rw [sub_zero,abs_of_nonneg hx.1]; exact hx.2.trans_lt small)
  obtain ⟨d,ad,dir⟩ := ax.orient ha h (show 0 ≤ L/2 by linarith) (by linarith)
    (here.mono_left (Icc_subset_Icc_right (by linarith)))
  let g (u : ℝ) := ⟪d,γ u⟫_ℝ
  have cg : Continuous g := continuous_const.inner h.cont
  have mono : MonotoneOn g (Icc 0 (L/2)) := by
    intro x hx y hy hxy
    apply sub_nonneg.mp
    change 0 ≤ ⟪d,γ y⟫_ℝ - ⟪d,γ x⟫_ℝ
    rw [← inner_sub_right]
    exact (mul_nonneg ha.le dist_nonneg).trans (dir x y hx.1 hxy hy.2)
  have hq : L/4 ∈ Icc 0 (L/2) := ⟨by linarith,by linarith⟩
  have mid : g (L/4) ∈ Icc (g L) (g (L/2)) := by
    rw [show g L = g 0 from congrArg (fun x => ⟪d,x⟫_ℝ) (by simpa using h.period 0 : γ L = γ 0)]
    exact ⟨mono ⟨le_rfl,by linarith⟩ hq hq.1, mono hq ⟨by linarith,le_rfl⟩ hq.2⟩
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' (by linarith : L/2 ≤ L) cg.continuousOn mid
  exact h.simple (L/4) x (by linarith [hx.1]) (by linarith [hx.2])
    (ad.injective ha (here ⟨hq.1,by linarith⟩) (here ⟨by linarith [hx.1],hx.2⟩) eq.symm)

private lemma translate_into {l r t x : ℝ} (h : SimpleTrace γ L)
    (hx : x ∈ Icc l r) (he : γ t = γ x) : ∃ k : ℤ, t - k • L ∈ Icc l r := by
  obtain ⟨k,⟨hlo,hhi⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico h.pos t l
  refine ⟨k,hlo,?_⟩
  by_contra! big
  exact h.simple x (t - k • L) (hx.2.trans_lt big) (by linarith only [hx.1,hhi])
    (he.symm.trans (h.period.sub_zsmul_eq k).symm)

theorem Secants.cover (hs : Secants (range γ) a δ) (ha : 0 < a) (ha' : a ≤ 1)
    (hd : 0 < δ) (h : SimpleTrace γ L) (short : ∀ x y, ‖γ x - γ y‖ ≤ |x-y|)
    (unit : ∀ x y, variationOnFromTo γ univ x y = y-x) : Cover γ L a (a*(δ/4)) := by
  have lower := period_lower h hs ha short
  refine ⟨h.period,short,?_⟩
  intro s
  let l := s-δ/4
  let r := s+δ/4
  have hl : l ≤ s := by unfold l; linarith
  have hr : s ≤ r := by unfold r; linarith
  have gap : r < l+L := by unfold r l; linarith
  have here : MapsTo γ (Icc l r) (range γ ∩ ball (γ s) δ) := by
    intro x hx
    refine ⟨mem_range_self x,?_⟩
    rw [mem_ball,dist_eq_norm]
    apply (short _ _).trans_lt
    obtain ⟨lo,hi⟩ := hx
    unfold l at lo
    unfold r at hi
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  obtain ⟨e,ax⟩ := hs (γ s) (mem_range_self _)
  obtain ⟨d,ad,dir⟩ := ax.orient ha h (hl.trans hr) gap here
  refine ⟨l,r,d,hl,hr,gap,ad.1,fun _ _ hu huv hv => dir.arclength ha unit hu huv hv,?_⟩
  intro t close
  have near : γ t ∈ range γ ∩ ball (γ s) δ := by
    refine ⟨mem_range_self _,?_⟩
    rw [mem_ball,dist_eq_norm]
    exact close.trans_le (by nlinarith)
  have sm := (abs_real_inner_le_norm d (γ t - γ s)).trans_lt (by rw [ad.1,one_mul]; exact close)
  have lo := dir.arclength ha unit le_rfl hl hr
  have hi := dir.arclength ha unit hl hr le_rfl
  rw [inner_sub_right,abs_lt] at sm
  rw [inner_sub_right,show s-l = δ/4 by unfold l; ring] at lo
  rw [inner_sub_right,show r-s = δ/4 by unfold r; ring] at hi
  have cont : Continuous (fun x => ⟪d,γ x⟫_ℝ) := continuous_const.inner h.cont
  have mid : ⟪d,γ t⟫_ℝ ∈ Icc ⟪d,γ l⟫_ℝ ⟪d,γ r⟫_ℝ := ⟨by linarith,by linarith⟩
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc (hl.trans hr) cont.continuousOn mid
  exact translate_into h hx (ad.injective ha near (here hx) eq.symm)

theorem Tame.cover_of_secants (ht : Tame K) (hs : Secants K a δ)
    (ha : 0 < a) (ha' : a ≤ 1) (hd : 0 < δ) :
    ∃ γ L, 0 < L ∧ range γ = K ∧ Cover γ L a (a*(δ/4)) := by
  obtain ⟨f,P,hf,rfl⟩ := ht.trace
  obtain ⟨γ,L,h,eq,short,unit⟩ := hf.arclength (hs.locallyBounded ha hd hf)
  rw [← eq] at hs
  exact ⟨γ,L,h.pos,eq,hs.cover ha ha' hd h short unit⟩

#print axioms Tame.cover_of_secants

end Diao
end
