module

public import Diao.Shores

/-! Coverage and transfer of the original crossings, before assigning
window numbers. In particular the crossing count is computed in the
parent, even if the read-back map has moved the crossing squares. -/

@[expose] public section

open Set Function Topology Metric

noncomputable section
namespace Diao.Material.Caps.Route.Slice
open Surgery (Sphere)
open Paint.Radial (disk)

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} {R : C.Route q} {r : ℝ} {x : Sphere} {b : Bool} (L : R.Slice r)

def strip := L.field ∪ ⋃ j, L.bridge j

lemma free (j) : Disjoint (L.wide j) L.field :=
  (R.E.narrow (2*r) (R.side j)).mono (L.deeper j) inter_subset_left

lemma shown (j) : L.bridge j ⊆ visible L.A := by
  intro x m k
  obtain ⟨i,n⟩ := mem_iUnion.mp k
  obtain rfl : i = j.val := by_contra fun h => disjoint_left.mp (C.apart h)
    (L.mask.small i (interior_subset n)) (L.outer j m.1)
  exact m.2 n

lemma over : L.child false ∪ L.child true ∪ (L.s.H ⁻¹' L.strip) = p.U := by
  apply subset_antisymm (union_subset (union_subset (L.subset _) (L.subset _)) _)
  · intro x h
    have m : L.s.H x ∈ visible L.A := L.s.cover.subset (mem_image_of_mem _ h)
    by_cases k : L.s.H x ∈ ⋃ j, interior (L.wide j)
    · obtain ⟨j,n⟩ := mem_iUnion.mp k
      exact .inr (.inr (mem_iUnion.mpr ⟨j,interior_subset n,fun t => m (mem_iUnion.mpr ⟨j,t⟩)⟩))
    rcases (R.E.covers (2*r)).symm.subset (mem_univ (L.s.H x)) with (a|a)|a
    · exact .inl (.inl ⟨a,k⟩)
    · exact .inl (.inr ⟨a,k⟩)
    exact .inr (.inl ⟨a,m⟩)
  intro x h
  apply L.s.H.injective.mem_set_image.mp; rw [L.s.cover]
  exact union_subset inter_subset_right (iUnion_subset L.shown) (show L.s.H x ∈ L.strip from h)

lemma narrow (b) : Disjoint (interior (L.child b)) (L.s.H ⁻¹' L.strip) := by
  refine disjoint_left.mpr fun x m k => ?_
  have a := interior_mono (L.lifted b) m
  rw [← L.s.H.preimage_interior] at a
  rcases (show L.s.H x ∈ L.strip from k) with n|n
  · exact disjoint_left.mp (R.E.narrow _ b) a n.1
  obtain ⟨j,h⟩ := mem_iUnion.mp n
  have cl : closure (interior (L.wide j)) = L.wide j := by
    refine subset_antisymm (closure_minimal interior_subset
      (Paint.Radial.region (C.emb _) (L.doubled _)).closed) ?_
    rw [wide,Paint.Radial.inside (C.emb _) (L.doubled _),disk,← closure_ball (0:ℂ) (L.doubled j).ne']
    exact image_closure_subset_closure_image (C.emb _).continuous
  have u : L.child b ⊆ (L.s.H ⁻¹' interior (L.wide j))ᶜ := fun _ h t => h.2 (mem_iUnion.mpr ⟨j,t⟩)
  have v := interior_mono u m
  rw [interior_compl,← L.s.H.preimage_closure,cl] at v
  exact v h.1

lemma protect {i : D.crossings} (m : D.upper i ∈ p.U) (h : D.upper i ∈ R.T.side b) :
    g.block i 3 ⊆ interior (L.child b) := by
  have k : interior p.U ∩ interior (R.E.beyond (2*r) b) ⊆
      R.E.beyond (2*r) b \ ⋃ j, interior (L.wide j) := by
    rintro x ⟨u,v⟩
    refine ⟨interior_subset v,fun n => ?_⟩
    obtain ⟨j,t⟩ := mem_iUnion.mp n
    exact L.outside j (interior_subset t) (interior_subset u)
  refine (image_subset_iff.mp (L.safe i m b h)).trans ?_
  rw [child,← L.s.H.preimage_interior]
  exact preimage_mono (interior_maximal k (isOpen_interior.inter isOpen_interior))

lemma ashore {i : D.crossings} (m : D.upper i ∈ p.U) : ∃ b, D.upper i ∈ R.T.side b := by
  obtain ⟨j,e⟩ := p.eye.surjective ⟨i.val,i.property,m⟩
  have off := R.cross j
  rw [Material.centre,e] at off
  exact (R.T.all off).elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)

lemma safe_child (safe : g.Buffered p.U) (b) : g.Buffered (L.child b) := by
  intro i
  by_cases m : D.upper i ∈ p.U
  · obtain ⟨c,h⟩ := ashore (R := R) (i := i) m
    rcases eq_or_ne b c with rfl|n
    · exact .inl (L.protect m h)
    exact .inr (((L.apart n.symm).preimage _).mono
      ((L.protect m h).trans (interior_subset.trans (L.lifted _))) (L.lifted b))
  exact .inr (((safe i).resolve_left (fun k => m (interior_subset (k (g.middle i (by norm_num)))))).mono_right
    (L.subset b))

lemma at_cross {i : D.crossings} (m : D.upper i ∈ p.U) (h : D.upper i ∈ R.T.side b) :
    D.upper i ∈ L.child b := interior_subset (L.protect m h (g.middle i (by norm_num)))

lemma partition : p.active ⊆ D.upper ⁻¹' L.child false ∪ D.upper ⁻¹' L.child true := by
  rintro x ⟨hx,m⟩
  obtain ⟨_|_,h⟩ := ashore (R := R) (i := ⟨x,hx⟩) m
  · exact .inl (L.at_cross (i := ⟨x,hx⟩) m h)
  exact .inr (L.at_cross (i := ⟨x,hx⟩) m h)

lemma population {w : Material g} (eq : w.U = L.child b) : w.size.crossings = (R.counts b).crossings := by
  let f := Subtype.val ∘ p.eye
  have e : w.active = f '' (p.centre ⁻¹' R.T.side b) := by
    ext x
    rw [active,eq]
    constructor
    · rintro ⟨hx,u⟩
      obtain ⟨j,t⟩ := p.eye.surjective ⟨x,hx,L.subset b u⟩
      refine ⟨j,?_,congrArg Subtype.val t⟩
      rw [mem_preimage,Material.centre,t]
      by_contra k
      obtain ⟨c,h⟩ := ashore (R := R) (i := ⟨x,hx⟩) (L.subset b u)
      exact disjoint_left.mp (L.apart (show b ≠ c by rintro rfl; exact k h)) (L.lifted b u)
        (L.lifted c (L.at_cross (i := ⟨x,hx⟩) (L.subset b u) h))
    rintro ⟨j,h,rfl⟩
    exact ⟨(p.eye j).property.1,L.at_cross (i := ⟨_,(p.eye j).property.1⟩) (p.eye j).property.2 h⟩
  exact (congrArg ncard e).trans (ncard_image_of_injective _ (Subtype.val_injective.comp p.eye.injective))

#print axioms over
#print axioms safe_child
#print axioms population

end Diao.Material.Caps.Route.Slice
end
