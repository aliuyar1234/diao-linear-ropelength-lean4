module

public import Diao.Annuli
import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Circle.Degree
import TauCeti.Topology.Homeomorph.SetCongr

/-!
Match the inner boundary maps of two annuli up to a real linear isometry
of the disk, without moving their outer boundaries. Allowing a reflection
here removes the need to compare orientations of two unrelated charts.
-/

@[expose] public section

open Set Metric Function Topology TauCeti

noncomputable section
namespace Diao.Plane

abbrev Spin := ℂ ≃ₗᵢ[ℝ] ℂ
abbrev Rim := sphere (0:ℂ) 1

private theorem spin (a b : Circle ≃ₜ Circle) :
    ∃ Φ : AmbientIsotopy Circle, ∃ L : Spin,
      ∀ u, (b (Φ.finalHomeomorph u) : ℂ) = L (a u) := by
  let π : (Circle ≃ₜ Circle) →* AmbientMappingClassGroup Circle := QuotientGroup.mk' _
  have rc : ∃ (r : Circle ≃ₜ Circle) (L : Spin), π r = π b * (π a)⁻¹ ∧
      ∀ z, (r z : ℂ) = L z := by
    rcases Circle.eq_one_or_eq_mk_inv (π b * (π a)⁻¹) with e|e
    · exact ⟨1,LinearIsometryEquiv.refl ℝ ℂ,(map_one π).trans e.symm,fun _ => rfl⟩
    exact ⟨Homeomorph.inv Circle,Complex.conjLIE,e.symm,Circle.coe_inv_eq_conj⟩
  obtain ⟨r,L,e,hl⟩ := rc
  have ht : π (b⁻¹ * (r*a)) = 1 := by
    rw [map_mul,map_mul,map_inv,e,inv_mul_cancel_right,inv_mul_cancel]
  obtain ⟨Φ,hΦ⟩ := mem_ambientIsotopicToIdSubgroup.mp ((QuotientGroup.eq_one_iff _).mp ht)
  refine ⟨Φ,L,fun u => ?_⟩
  rw [hΦ,Homeomorph.mul_apply,Homeomorph.mul_apply]
  exact (congrArg Subtype.val (b.apply_symm_apply _)).trans (hl _)

private theorem align (a b : Rim ≃ₜ Circle) :
    ∃ (T : Rim × unitInterval ≃ₜ Rim × unitInterval) (L : Spin),
      (∀ u, T (u,0) = (u,0)) ∧ ∀ u, ∃ v, T (u,1) = (v,1) ∧ (b v:ℂ) = L (a u) := by
  let i : Circle ≃ₜ Rim := Circle.homeomorphSphere
  obtain ⟨Φ,L,h⟩ := spin (i.trans a) (i.trans b)
  let q := (Homeomorph.prodComm Rim unitInterval).trans ((Homeomorph.refl _).prodCongr i.symm)
  let T := q.trans (Φ.totalHomeomorph.trans q.symm)
  have act (u : Rim) (t : unitInterval) : T (u,t) = (i (Φ.toContinuousMap (t,i.symm u)),t) := by
    change q.symm (Φ.totalHomeomorph (t,i.symm u)) = _
    rw [Φ.totalHomeomorph_apply]; rfl
  refine ⟨T,L,fun u => by rw [act,Φ.map_zero_left,i.apply_symm_apply],fun u => ?_⟩
  refine ⟨_,act u 1,?_⟩
  have eq := h (i.symm u)
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,i.apply_symm_apply,
    Φ.finalHomeomorph_apply,Φ.final_apply] at eq
  exact eq

variable {A B J : Set ℂ} {r : ℝ}

private lemma inner (a : Rim × unitInterval ≃ₜ A)
    (h : (fun p => (a p:ℂ)) '' (univ ×ˢ {1}) = J) :
    ∃ e : Rim ≃ₜ J, ∀ u, (e u:ℂ) = a (u,1) := by
  let f (u : Rim) := (a (u,1) : ℂ)
  have c : Continuous f := continuous_subtypeVal.comp
    (a.continuous.comp (continuous_id.prodMk continuous_const))
  have i : Injective f := fun _ _ e => (Prod.mk.inj (a.injective (Subtype.ext e))).1
  have im : range f = J := by rwa [prod_singleton,← image_comp,image_univ] at h
  exact ⟨(c.isClosedEmbedding i).toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr im),
    fun _ => rfl⟩

theorem turnAnnuli (hr : 0 < r) (a : Rim × unitInterval ≃ₜ A) (b : Rim × unitInterval ≃ₜ B)
    (outer : ∀ u, (a (u,0):ℂ) = b (u,0))
    (ia : (fun p => (a p:ℂ)) '' (univ ×ˢ {1}) = sphere 0 r)
    (ib : (fun p => (b p:ℂ)) '' (univ ×ˢ {1}) = J)
    (φ : sphere (0:ℂ) r ≃ₜ J) {f : ℂ → ℂ} (hφ : ∀ z, (φ z:ℂ) = f z) :
    ∃ (g : ℂ → ℂ) (L : Spin), ContinuousOn g A ∧ BijOn g A B ∧
      (∀ u, g (a (u,0)) = a (u,0)) ∧ EqOn (f ∘ L) g (sphere 0 r) := by
  obtain ⟨p,hp⟩ := inner a ia
  obtain ⟨q,hq⟩ := inner b ib
  let circle := sphereCircleHomeomorph 0 hr
  obtain ⟨T,L,h₀,h₁⟩ := align (p.trans circle) ((q.trans φ.symm).trans circle)
  obtain ⟨g,cg,hg,act⟩ := matchAnnuli a (T.trans b)
  refine ⟨g,L,cg,hg,fun u => by rw [act,Homeomorph.trans_apply,h₀,outer],?_⟩
  intro z hz
  obtain ⟨u,hu⟩ := p.surjective ⟨z,hz⟩
  obtain ⟨v,hv,eq⟩ := h₁ u
  have sc (x : sphere (0:ℂ) r) : r • (circle x:ℂ) = x := by
    have nz : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp [circle,Complex.real_smul,mul_div_cancel₀ _ nz]
  have he : (φ.symm (q v):ℂ) = L z := by
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,Homeomorph.trans_apply,hu] at eq
    have h := congrArg (r • ·) eq
    rw [sc,← map_smul,sc] at h
    exact h
  have e : (a (u,1):ℂ) = z := (hp u).symm.trans (congrArg Subtype.val hu)
  rw [comp_apply,← he,← hφ,φ.apply_symm_apply,hq,← e,act,Homeomorph.trans_apply,hv]

#print axioms turnAnnuli

end Diao.Plane
end
