module

public import Diao.Hand
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-! Cap the negative side of an open cylinder. The entire positive
half of its parametrization remains unchanged. -/

@[expose] public section

open Set Function Topology Filter Metric TauCeti

noncomputable section
namespace Diao.Paint
open Diagram (Grid)
open Surgery (Sphere)
open Plot (Cylinder Phase)
open Plot.Equator (polar norm_polar)
open Radial (point disk w)

variable {A : Set Sphere}

lemma Radial.shell (p : Cylinder) : (Plot.Equator.polar p).val = Real.exp p.1 • w p.2 := by
  change Real.exp p.1 • (Circle.homeomorphSphere (AddCircle.homeomorphCircle one_ne_zero p.2)).val = _
  rw [Circle.coe_homeomorphSphere_apply]; rfl

private theorem Region.extend_disk (h : Region A) {g : ℂ → Sphere}
    (cg : ContinuousOn g (sphere 0 1)) (ig : InjOn g (sphere 0 1)) (bd : g '' sphere 0 1 = frontier A) :
    ∃ j : ℂ → Sphere, IsOpenEmbedding j ∧ EqOn j g (sphere 0 1) ∧ disk j 1 = A := by
  let L : ℂ ≃ₜ Grid := Complex.equivRealProdCLM.toHomeomorph
  let M := L '' closedBall 0 1
  have cm : IsCompact M := (isCompact_closedBall _ _).image L.continuous
  have ne : (interior M).Nonempty := by
    rw [← show L '' _ = interior M from L.image_interior _,interior_closedBall _ one_ne_zero]
    exact (nonempty_ball.mpr one_pos).image _
  have e : frontier M = L '' sphere 0 1 := by rw [← frontier_closedBall _ one_ne_zero,L.image_frontier]
  have j : IsJordanCurve (frontier M) := by
    rw [e]; exact (isJordanCurve_sphere _ one_pos).image L.continuous.continuousOn L.injective.injOn
  have maps : MapsTo L.symm (frontier M) (sphere 0 1) := by rw [e]; rintro _ ⟨x,m,rfl⟩; rwa [L.symm_apply_apply]
  have edge : (g ∘ L.symm) '' frontier M = frontier A := by
    rw [e,image_comp,(show LeftInverse L.symm L from L.symm_apply_apply).image_image,bd]
  obtain ⟨k,emb,eq,sub⟩ := fill cm j (cg.comp L.symm.continuous.continuousOn maps)
    (ig.comp L.symm.injective.injOn maps) h.ext (mapsTo_iff_image_subset.mpr (edge.subset.trans
      h.closed.frontier_subset))
  have onto := covers cm ne emb.continuous.continuousOn emb.injective.injOn sub h.con (eq.image_eq.trans edge)
  refine ⟨k ∘ L,emb.comp L.isOpenEmbedding,fun x m => ?_,by rw [disk,image_comp]; exact onto⟩
  simpa only [comp_apply,L.symm_apply_apply] using eq (e.symm.subset (mem_image_of_mem L m))

theorem Region.funnel (h : Region A) {F : Cylinder → Sphere} (b : IsOpenEmbedding F) {x : ℝ}
    (side : ∀ p, F p ∈ A ↔ p.1 ≤ x) (rim : frontier A = range (fun z => F (x,z))) :
    ∃ k : ℂ → Sphere, IsOpenEmbedding k ∧ disk k 1 = A ∧
      ∀ s ≥ (0:ℝ), ∀ z, point k (Real.exp s) z = F (x+s,z) := by
  classical
  let E (p : Cylinder) : ℂ := polar p
  have e : IsOpenEmbedding E := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp polar.isOpenEmbedding
  let J := invFun E
  have j (p) : J (E p) = p := leftInverse_invFun e.injective p
  have k (z : ℂ) (hz : 1 ≤ ‖z‖) : E (J z) = z := by
    have nz : z ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hz)
    obtain ⟨p,eq⟩ := polar.surjective ⟨z,nz⟩
    exact invFun_eq ⟨p,congrArg Subtype.val eq⟩
  have cj : ContinuousOn J {z | 1 ≤ ‖z‖} := e.isEmbedding.continuousOn_iff.mpr
    (continuousOn_id.congr (fun z h => k z h))
  have ij : InjOn J {z | 1 ≤ ‖z‖} := fun a ha b hb r => (k a ha).symm.trans ((congrArg E r).trans (k b hb))
  have norm (z) (h : 1 ≤ ‖z‖) : Real.exp (J z).1 = ‖z‖ :=
    (norm_polar _).symm.trans (congrArg Norm.norm (k z h))
  let t := (Homeomorph.addLeft x).prodCongr (Homeomorph.refl Phase)
  let g := F ∘ t ∘ J
  have cg := (b.continuous.comp t.continuous).comp_continuousOn cj
  have ig : InjOn g {z | 1 ≤ ‖z‖} := fun _ ha _ hb l => ij ha hb (t.injective (b.injective l))
  have miss (z : ℂ) (hz : 1 < ‖z‖) : g z ∉ A := by
    have lt := Real.one_lt_exp_iff.mp ((norm z hz.le).symm ▸ hz : 1 < Real.exp (J z).1)
    exact fun q => (lt_add_of_pos_right x lt).not_ge ((side _).mp q)
  have rule (s z) : point g (Real.exp s) z = F (x+s,z) := by
    rw [point,← show E (s,z) = Real.exp s • w z from Radial.shell _]
    change F (t (J (E (s,z)))) = _
    rw [j]; rfl
  have sub : sphere (0:ℂ) 1 ⊆ {z | 1 ≤ ‖z‖} := fun z hz => (mem_sphere_zero_iff_norm.mp hz).ge
  have atOne (z) : g (w z) = F (x,z) := by simpa [point] using rule 0 z
  have eq : g '' sphere 0 1 = frontier A := by
    rw [rim]
    refine subset_antisymm ?_ (range_subset_iff.mpr fun z => ⟨_,mem_sphere_zero_iff_norm.mpr
      (Radial.norm z),atOne z⟩)
    rintro _ ⟨u,m,rfl⟩
    obtain ⟨z,rfl⟩ := Radial.onto (mem_sphere_zero_iff_norm.mp m)
    exact ⟨_,(atOne z).symm⟩
  obtain ⟨u,emb,fit,all⟩ := h.extend_disk (cg.mono sub) (ig.mono sub) eq
  let B := closedBall (0:ℂ) 1
  let v := B.piecewise u g
  have cv : Continuous v := continuous_piecewise
    (by unfold B; rw [frontier_closedBall _ one_ne_zero]; exact fun _ a => fit a)
    emb.continuous.continuousOn (cg.mono (by
      unfold B; rw [closure_compl,interior_closedBall _ one_ne_zero]; intro z hz
      exact le_of_not_gt fun l => hz (mem_ball_zero_iff.mpr l)))
  have vin {z} (hz : z ∈ B) : v z = u z := piecewise_eq_of_mem _ _ _ hz
  have out {z} (hz : z ∉ B) : v z = g z := piecewise_eq_of_notMem _ _ _ hz
  have lt {z} (hz : z ∉ B) : 1 < ‖z‖ := lt_of_not_ge fun t => hz (mem_closedBall_zero_iff.mpr t)
  have sep {p q} (m : p ∈ B) (n : q ∉ B) : v p ≠ v q := by
    rw [vin m,out n]; exact fun e => miss q (lt n) (all.subset ⟨p,m,e⟩)
  have iv : Injective v := by
    intro p q a
    by_cases m : p ∈ B <;> by_cases n : q ∈ B
    · rw [vin m,vin n] at a; exact emb.injective a
    · exact (sep m n a).elim
    · exact (sep n m a.symm).elim
    rw [out m,out n] at a; exact ig (lt m).le (lt n).le a
  refine ⟨v,cv.isOpenEmbedding_of_injective (E := ℂ) (F := Surgery.Plane) iv (by simp [Surgery.Plane]),
    (show EqOn v u B from fun _ => vin).image_eq.trans all,?_⟩
  intro s l z
  rw [← rule,point,point]
  by_cases m : Real.exp s • w z ∈ B
  · rw [vin m]
    exact fit (mem_sphere_zero_iff_norm.mpr ((mem_closedBall_zero_iff.mp m).antisymm (by
      rw [Radial.radial (Real.exp_pos _).le]; exact Real.one_le_exp_iff.mpr l)))
  exact out m

#print axioms Region.funnel

end Diao.Paint
end
