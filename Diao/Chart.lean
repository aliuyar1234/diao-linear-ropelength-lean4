module

public import Diao.Diagram
import TauCeti.Analysis.Normed.Module.Ball.Radial.OrderIso
import TauCeti.Topology.Homeomorph.Extend
import TauCeti.Topology.Homotopy.Isotopy.Alexander

/-!
An alternative to straightening the *whole* carrier sphere. A punctured
bicollar gives an open chart with source ℝ³. If this chart is a translation
on even one little ball, it preserves the knot type of every compact set:
squeeze the set into that ball, do the same squeeze in the chart and extend
by the identity. The two squeezes have compact support. No quantitative
control of the chart, or of the inverse squeeze, is used.
-/

@[expose] public section

open Function Set Metric Topology

noncomputable section
namespace Diao

variable {K J : Set Space}

theorem Isotopic.refl (K : Set Space) : Isotopic K K :=
  ⟨Homeomorph.refl _,fun _ => rfl,fun _ => rfl,image_id _⟩

theorem Isotopic.symm (h : Isotopic K J) : Isotopic J K := by
  obtain ⟨H,ht,h₀,rfl⟩ := h
  refine ⟨H.symm,fun p => ?_, fun x => H.symm_apply_eq.mpr (h₀ x).symm, ?_⟩
  · exact (ht (H.symm p)).symm.trans (congrArg Prod.fst (H.apply_symm_apply p))
  rw [image_image]
  refine (image_congr (g := id) ?_).trans (image_id _)
  intro x _
  have he : (1,(H (1,x)).2) = H (1,x) := Prod.ext (ht (1,x)).symm rfl
  rw [he, H.symm_apply_apply]; rfl

theorem Tame.move (h : Tame K) (e : Isotopic K J) : Tame J := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,e.symm.trans hp⟩

theorem Isotopic.bounded (H : Space ≃ₜ Space) {C : ℝ} (hC : ∀ x, ‖H x - x‖ ≤ C) :
    Isotopic K (H '' K) := by
  let F := H.alexanderIsotopy C hC
  refine ⟨F.totalHomeomorph,fun p => ?_,fun x => ?_,image_congr ?_⟩
  · rw [F.totalHomeomorph_apply]
  · rw [F.totalHomeomorph_apply,F.map_zero_left]
  intro x _
  rw [F.totalHomeomorph_apply]
  exact (F.final_apply x).symm.trans (H.alexanderIsotopy_final C hC x)

theorem Isotopic.supported (H : Space ≃ₜ Space) {S : Set Space} (hs : IsCompact S)
    (fix : ∀ x ∉ S, H x = x) : Isotopic K (H '' K) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (H.continuous.sub continuous_id).continuousOn
  apply Isotopic.bounded H (C := max 0 C)
  intro x
  by_cases hx : x ∈ S
  · exact (hC x hx).trans (le_max_right _ _)
  simp [fix _ hx]

theorem Isotopic.translate (K : Set Space) (b : Space) : Isotopic K ((fun x => x+b) '' K) :=
  .bounded (Homeomorph.addRight b) (C := ‖b‖) (fun x => by
    change ‖x+b-x‖ ≤ ‖b‖
    rw [add_sub_cancel_left])

def FlatGerm (F : Space → Space) : Prop :=
  ∃ p b : Space, ∃ δ > (0:ℝ), ∀ x ∈ closedBall p δ, F x = x+b

/-- The germ can be far from the knot. All of `K` must fit in the source
of the chart; a collection of unrelated charts would not suffice. -/
theorem isotopic_chart {F : Space → Space} (hK : IsCompact K)
    (hF : IsOpenEmbedding F) (hg : FlatGerm F) : Isotopic K (F '' K) := by
  obtain ⟨p,b,δ,hδ,flat⟩ := hg
  let e := Homeomorph.addRight p
  obtain ⟨r,hr⟩ := (hK.image e.symm.continuous).isBounded.subset_closedBall 0
  obtain ⟨ρ,hρ,small⟩ := TauCeti.exists_homeomorph_mapsTo_closedBall (E := Space) (r := r) hδ
  let S := e '' closedBall 0 (2*r)
  have hs : IsCompact S := (isCompact_closedBall _ _).image e.continuous
  let G := e.symm.trans (ρ.trans e)
  have fix (x : Space) (hx : x ∉ S) : G x = x := by
    have large : 2*r ≤ ‖e.symm x‖ := le_of_not_ge fun he =>
      hx ⟨_,mem_closedBall_zero_iff.mpr he,e.apply_symm_apply _⟩
    change e (ρ (e.symm x)) = x
    rw [hρ _ large,e.apply_symm_apply]
  have smallG : MapsTo G K (closedBall p δ) := by
    intro x hx
    change dist (ρ (e.symm x) + p) p ≤ δ
    rw [dist_eq_norm,add_sub_cancel_right]
    exact mem_closedBall_zero_iff.mp (small (hr (mem_image_of_mem e.symm hx)))
  have hc := hs.image hF.continuous
  obtain ⟨H,comm,hH⟩ := hF.exists_homeomorph_extend G hc.isClosed (image_subset_range _ _)
    (fun x hx => fix x (fun h => hx (mem_image_of_mem F h)))
  have eq : (fun x => x+b) '' (G '' K) = H '' (F '' K) := by
    rw [image_image, image_image]
    exact image_congr fun x hx => (flat _ (smallG hx)).symm.trans (comm x).symm
  have move := (Isotopic.supported G hs fix (K := K)).trans (Isotopic.translate _ b)
  rw [eq] at move
  exact move.trans (Isotopic.supported H hc hH).symm

/-- A test on the chart, its crossing data and its trace. It does not take
an ambient isotopy or a homeomorphism of the exterior as input. -/
def Diagram.Carried (D : Diagram) (J : Set Space) : Prop :=
  ∃ (F : Space → Space) (h : Space → ℝ), IsOpenEmbedding F ∧ FlatGerm F ∧
    ContinuousOn h D.knot ∧ D.KeepsOver h ∧ F '' D.resolution h = J

theorem Diagram.Carried.isotopic {D : Diagram} (h : D.Carried J) : Isotopic D.knot J := by
  obtain ⟨F,u,hF,hg,hc,ho,rfl⟩ := h
  have compact : IsCompact (D.resolution u) := D.compact.image_of_continuousOn
    ((continuous_foot _).continuousOn.add (hc.smul continuousOn_const))
  exact (D.isotopic_resolution hc ho).trans (isotopic_chart compact hF hg)

#print axioms isotopic_chart
#print axioms Diagram.Carried.isotopic

end Diao
end
