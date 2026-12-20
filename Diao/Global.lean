module

public import Diao.Assembly
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
One application of invariance of domain, after the last gluing. The
ambient frame of the output can be reset by a rigid motion, including a
reflection if the germ reverses orientation. It is the reset chart that
preserves knot type. The radius estimate uses its isometry, not its sign.
-/

public section

open Set Metric Topology

noncomputable section
namespace Diao

theorem Tile.open_of_whole {X : Tile} (src : X.src = univ) : IsOpenEmbedding X.f := by
  have hc := X.cont
  have hi := X.inj
  rw [src,continuousOn_univ] at hc
  rw [src,injOn_univ] at hi
  exact hc.isOpenEmbedding_of_injective (E := Space) (F := Space) hi rfl

private lemma cube_norm {x : Space} {d : ℝ} (hd : 0 ≤ d) (h : x ∈ (cube d).region) :
    ‖x‖ ≤ d := by
  obtain ⟨a,b,c⟩ := h
  dsimp [cube] at a b c
  apply (sq_le_sq₀ (norm_nonneg _) hd).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  linarith only [(sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr a,
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr b,
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr c,sq_nonneg d]

theorem Tile.carries {X : Tile} {D : Diagram} {h : Space → ℝ} {d a δ : ℝ}
    (src : X.src = univ) (spot : X.RigidSpot) (hc : ContinuousOn h D.knot) (ho : D.KeepsOver h)
    (hd : 0 ≤ d) (inside : X.target ⊆ (cube d).region)
    (good : Secants (X.trace (D.resolution h)) a δ) :
    ∃ (J : Set Space) (p : Space), D.Carried J ∧ Secants J a δ ∧ ∀ x ∈ J, dist x p ≤ d := by
  obtain ⟨p,r,hr,E,_,eq⟩ := spot
  let F := E.symm ∘ X.f
  have hg : FlatGerm F := by
    refine ⟨p,0,r,hr,fun x hx => ?_⟩
    rw [show F x = E.symm (X.f x) from rfl,eq hx,E.symm_apply_apply,add_zero]
  have hf : IsOpenEmbedding F := E.symm.toHomeomorph.isOpenEmbedding.comp (open_of_whole src)
  refine ⟨E.symm '' X.trace (D.resolution h),E.symm 0,⟨F,h,hf,hg,hc,ho,?_⟩,good.rigid _,?_⟩
  · rw [trace,src,univ_inter,image_image]; rfl
  rintro _ ⟨x,hx,rfl⟩
  rw [E.symm.dist_map,dist_zero_right]
  exact cube_norm hd (inside (X.trace_sub _ hx))

#print axioms Tile.open_of_whole
#print axioms Tile.carries

end Diao
end
