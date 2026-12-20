module

public import Diao.Bandstand

/-! Identify the actual embedded boundary circles of the field. -/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao.Material.Caps.Route.Slice.Stage
open Surgery (Sphere)
open Signals Rack

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} {R : C.Route q} {r : ℝ} {L : R.Slice r} (S : L.Stage)

abbrev Slots := {i // S.T.split i = true}
abbrev slots : R.Fork ≃ S.Slots := S.P.positions
def circle (a : S.T.Socket) := S.deck ∘ S.B.slate S.T ∘ S.B.ringAt S.T a

lemma circle_emb (a) : IsEmbedding (S.circle a) := by
  let _ : Fact (0 < Belt.period (S.T.count a)) := ⟨Belt.pos _⟩
  have c : Continuous (S.B.ringAt S.T a) := continuous_subtypeVal.comp
    ((S.B.hinge_continuous S.T a).comp (continuous_id.prodMk continuous_const))
  refine S.deck_emb.comp ((S.B.slate _).isEmbedding.comp (c.isClosedEmbedding ?_).isEmbedding)
  intro x y h
  exact (S.B.hinge_read S.T a x center).symm.trans
    ((congrArg (fun z => (S.B.reference S.T).read a z center) (Subtype.ext h)).trans
      (S.B.hinge_read S.T a y center))

lemma circle_ink (a) (x) : S.circle a x ∈ D.upper '' D.knot ↔ x ∈ range label := by
  rw [circle,comp_apply,comp_apply,S.deck_ink,S.B.slate_path]
  exact ((S.B.reference S.T).read_mark a _).symm.trans
    (iff_of_eq (congrArg (· ∈ range label) (S.B.hinge_read S.T a x center)))

lemma circle_range (a) : range (S.circle a) = S.deck '' {p | p.val ∈ S.B.boundary S.T a} := by
  rw [circle,range_comp]
  congr 1; ext x
  obtain ⟨y,rfl⟩ := (S.B.slate S.T).surjective x
  rw [range_comp,(S.B.slate _).injective.mem_set_image,S.B.ring_iff]; rfl

lemma read_boundary (a) {U : Set Sphere} (sub : U ⊆ L.field)
    (m : ∀ x : S.Deck, S.display x.val ∈ U ↔ x.val ∈ S.B.boundary S.T a) :
    range (S.circle a) = L.s.H ⁻¹' U := by
  rw [S.circle_range]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x,h,rfl⟩; rw [mem_preimage,deck,L.s.H.apply_symm_apply]; exact (m x).mpr h
  intro y h
  obtain ⟨x,rfl⟩ := S.deck_range.symm.subset (preimage_mono sub h)
  rw [mem_preimage,deck,L.s.H.apply_symm_apply] at h
  exact ⟨x,(m x).mp h,rfl⟩

lemma short_range (j : R.Fork) : range (S.circle (.inr (S.slots j))) = p.rim j := by
  rw [← L.s.H.preimage_image (p.rim j),L.s.rim]
  apply S.read_boundary
  · refine subset_inter ?_ (L.mask.off _)
    exact ((L.mask.fit _).closed.frontier_subset.trans (L.in_band j)).trans
      (image_mono (prod_mono (Icc_subset_Icc (by linarith [L.slim.pos]) (by linarith [L.slim.pos])) subset_rfl))
  intro x
  rw [(L.mask.fit _).closed.frontier_eq,mem_sdiff,S.display_eq,(S.slot (S.a.range S.u _) j).1,
    (S.slot (S.a.range S.u _) j).2,(S.a.groups S.u x.property.1 j).1,(S.a.groups S.u x.property.1 j).2]
  change (_ ∧ _ ≤ _) ∧ ¬(_ ∧ _ < _) ↔ _ ∧ S.B.footDist (S.P.bin (.inr j)) x.val = aperture S.m
  exact ⟨fun h => ⟨h.1.1,h.1.2.antisymm (le_of_not_gt (fun t => h.2 ⟨h.1.1,t⟩))⟩,
    fun h => ⟨⟨h.1,h.2.le⟩,fun k => h.2.not_lt k.2⟩⟩

lemma rim_seen (b) : frontier (R.E.beyond (2*r) b) ⊆ L.field := by
  intro x m
  have n : x ∈ R.E.band (2*r) := by
    obtain ⟨z,rfl⟩ := (R.E.on_rim _ _).subset m
    exact ⟨(_,z),⟨abs_le.mp (show |signed b (2*r)| ≤ 2*r from by rw [abs_signed,abs_of_pos L.two]),trivial⟩,rfl⟩
  refine ⟨n,fun k => ?_⟩
  obtain ⟨j,h⟩ := mem_iUnion.mp k
  by_cases w : C.pole j ∈ R.T.J
  · exact L.split_off ((R.E.disk_region _ _).closed.frontier_subset m) ⟨j,w⟩ (interior_subset h)
  exact disjoint_left.mp (R.E.narrow _ _) (L.deeper ⟨j,w⟩ (L.contains _ (interior_subset h))) n

lemma long_range (b) : range (S.circle (.inl b)) = frontier (L.hole b none) := by
  rw [L.long_rim]
  apply S.read_boundary _ (rim_seen (L := L) b)
  intro x
  rw [R.E.on_rim]
  change R.E.f (S.u.axis (x.val 0),_) ∈ _ ↔ x.val 0 = signed b S.w
  rw [← S.u.axis.injective.eq_iff,S.u.tip]
  exact ⟨by rintro ⟨z,h⟩; exact (Prod.mk.inj (R.E.emb.injective h)).1.symm,
    fun e => ⟨_,congrArg R.E.f (Prod.ext e.symm rfl)⟩⟩

lemma probe (a) : ∃ f : ℝ → ℝ, StrictMono f ∧ f (-1/4) < f (-1/2) + Belt.period (S.T.count a) ∧
    ∀ t ∈ Icc (-1/2:ℝ) (-1/4), S.circle a (f t) = L.s.H.symm (S.display (S.B.sample S.T a t)) := by
  obtain ⟨f,h,k,u⟩ := S.B.samples S.T a
  exact ⟨f,h,k,fun t ht => congrArg (L.s.H.symm ∘ S.display) (u t ht)⟩

lemma top (x y) (m : rail x y ∈ barrel S.w) (h : |y| ≤ S.w/2) :
    L.s.H.symm (S.display (rail x y)) = S.chart (S.u.axis x,S.a.y (S.u.axis x) (azimuth S.w y)) := by
  rw [S.display_eq]
  exact congrArg S.chart (Prod.ext rfl ((S.a.top S.u m h).mpr ⟨rfl,rfl⟩))

#print axioms short_range
#print axioms long_range

end Diao.Material.Caps.Route.Slice.Stage
end
