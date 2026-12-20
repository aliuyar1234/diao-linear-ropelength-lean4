module

public import Diao.Radials

/-! Parametrize the small rim so that each selected ray ends at its
own angle. Extra test rays are used only for rims of degree zero,
one or two, and are stopped at their *last* contact. -/

@[expose] public section

open Set Function Topology Metric TauCeti

noncomputable section
namespace Diao.Paint.Radial
open Plot (Phase)
open Surgery (Sphere)

variable {k : ℂ → Sphere} {R : ℝ} {A : Set Sphere} {Z : Set Phase}

structure Contacts (k : ℂ → Sphere) (R : ℝ) (A : Set Sphere) (Z : Set Phase) where
  f : Phase → Sphere
  emb : IsEmbedding f
  full : range f = frontier A
  t : Phase → ℝ
  good : ∀ z, t z ∈ Ioo 0 R
  meets : ∀ z, point k (t z) z ∈ frontier A
  after : ∀ z r, t z < r → point k r z ∉ A
  align : ∀ z ∈ Z, f z = point k (t z) z

variable (d : Aperture k R A)
include d

theorem Aperture.contacts (emb : IsOpenEmbedding k) (pos : 0 < R) (fin : Z.Finite)
    (solo : 3 < Z.ncard → ∀ z ∈ Z, Single k A z) : Nonempty (Contacts k R A Z) := by
  obtain ⟨a⟩ := isJordanCurve_iff.mp d.jordan
  let e : Phase ≃ₜ frontier A := (AddCircle.homeomorphCircle one_ne_zero).trans a.symm
  let b := fun z => (e z).val
  have cb : Continuous b := continuous_subtypeVal.comp e.continuous
  have ib : Injective b := Subtype.val_injective.comp e.injective
  have val (z) : ∃ u : ({0}ᶜ : Set ℂ), k u = b z := by
    obtain ⟨x,_,hx⟩ := d.small (d.closed.frontier_subset (e z).property)
    refine ⟨⟨x,fun n => (e z).property.2 ?_⟩,hx⟩
    exact (show k 0 = (e z).val from by rw [← show x = 0 from n]; exact hx) ▸ d.origin
  choose u v using val
  have cu : Continuous u := by
    have c : Continuous (fun z => (u z).val) := emb.isEmbedding.continuous_iff.mpr (cb.congr (fun z => (v z).symm))
    exact c.subtype_mk (fun z => (u z).property)
  let p := homeomorphUnitSphereProd ℂ
  let g (x) := clock.symm (p (u x)).1
  let r (x) := (p (u x)).2.val
  have cg : Continuous g := clock.symm.continuous.comp (p.continuous.comp cu).fst
  have rp (x) : 0 < r x := (p (u x)).2.property
  have polar_b (x) : point k (r x) (g x) = b x := by
    unfold point w g
    rw [clock.apply_symm_apply]
    exact (congrArg (fun y => k (Subtype.val y)) (p.symm_apply_apply (u x))).trans (v x)
  choose t good meet after using d.last emb pos
  have pre (z : Z) : ∃ x, b x = point k (t z) z := by
    obtain ⟨x,h⟩ := e.surjective ⟨_,meet z⟩
    exact ⟨x,congrArg Subtype.val h⟩
  choose j m using pre
  have right (z : Z) : g (j z) = z := (eq emb (rp _) (good z).1 ((polar_b _).trans (m z))).2
  have same (z) (x) (h : g x = z) : point k (r x) z = b x := h ▸ polar_b x
  obtain ⟨f,h⟩ := Circular.section_fit fin cg j right (by
    intro l z hz x y hx hy
    have s : r x = r y := solo l _ hz ⟨rp x,(same _ _ hx).symm ▸ (e x).property⟩
      ⟨rp y,(same _ _ hy).symm ▸ (e y).property⟩
    apply ib; rw [← same _ _ hx,← same _ _ hy,s])
  refine ⟨b ∘ f,(cb.isClosedEmbedding ib).isEmbedding.comp f.isEmbedding,?_,t,good,meet,after,?_⟩
  · rw [f.surjective.range_comp]
    refine subset_antisymm (range_subset_iff.mpr fun z => (e z).property) ?_
    intro z hz; obtain ⟨x,hx⟩ := e.surjective ⟨z,hz⟩; exact ⟨x,congrArg Subtype.val hx⟩
  exact fun z hz => (congrArg b (h ⟨z,hz⟩)).trans (m _)

lemma Aperture.before (emb : IsOpenEmbedding k) {z r s} (single : Single k A z)
    (m : point k s z ∈ frontier A) (hr : 0 ≤ r) (lt : r < s) : point k r z ∈ interior A := by
  let f := fun t => point k t z
  have zero : f 0 ∈ interior A := by simpa [f,point] using d.origin
  have off : f '' Icc 0 r ⊆ (frontier A)ᶜ := by
    rintro _ ⟨x,h,rfl⟩ n
    rcases h.1.eq_or_lt with e|a
    · subst x; exact n.2 zero
    exact (h.2.trans_lt lt).ne (single ⟨a,n⟩ ⟨hr.trans_lt lt,m⟩)
  have cf : Continuous f := by unfold f point; fun_prop
  exact Plot.capture isOpen_interior (isPreconnected_Icc.image f cf.continuousOn)
    (off.trans (compl_subset_compl.mpr frontier_interior_subset))
    ⟨_,⟨0,left_mem_Icc.mpr hr,rfl⟩,zero⟩ ⟨r,right_mem_Icc.mpr hr,rfl⟩

#print axioms Aperture.contacts
#print axioms Aperture.before

end Diao.Paint.Radial
end
