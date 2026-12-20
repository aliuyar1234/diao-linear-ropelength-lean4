module

public import Diao.Casting

/-!
Restrict a chart in the common source to a closed submodel. This step
does not require the source to be compact or the chart to be onto. For
the strands, however, we retain equality of images, not just inclusion.
-/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao.Source

variable {A B E : Type} [TopologicalSpace A]
  {C : Set Space} {K : Set A} {T : Set B} {U : Set E} (s : Source C K)
  {f : B → A} {g : E → A}

theorem marked (x : s.src) : s.read x ∈ K ↔ x.val ∈ C := by
  exact (Set.ext_iff.mp s.ink.symm (s.read x)).trans s.inj.mem_set_image

def part (f : B → A) := Subtype.val '' (s.read ⁻¹' range f)

theorem inside {x} (hx : x ∈ s.part f) : x ∈ s.src := by
  obtain ⟨x,_,rfl⟩ := hx; exact x.property

theorem has_label {x} (hx : x ∈ s.part f) : ∃ b, f b = s.read ⟨x,s.inside hx⟩ := by
  obtain ⟨x,h,rfl⟩ := hx; exact h

def pick (f : B → A) (x : s.part f) := (s.has_label x.property).choose

lemma picked (x : s.part f) : f (s.pick f x) = s.read ⟨x,s.inside x.property⟩ :=
  (s.has_label x.property).choose_spec

variable [TopologicalSpace B] [TopologicalSpace E] (hf : IsClosedEmbedding f) (e : f ⁻¹' K = T)

def restrict : Source C T where
  src := s.part f
  closed := s.closed.isClosedEmbedding_subtypeVal.isClosedMap _ (hf.isClosed_range.preimage s.cont)
  read := s.pick f
  cont := by
    rw [hf.isEmbedding.continuous_iff]
    exact (s.cont.comp (continuous_subtypeVal.subtype_mk (fun x : s.part f => s.inside x.property))).congr
      fun x => (s.picked x).symm
  inj := by
    intro x y eq
    have h := congrArg f eq
    rw [s.picked x,s.picked y] at h
    exact Subtype.ext (congrArg (fun z : s.src => z.val) (s.inj h))
  ink := by
    rw [← e]
    ext b
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [mem_preimage,s.picked x,s.marked]; exact hx
    intro hb
    obtain ⟨x,hx,eq⟩ := s.ink.symm.subset hb
    let y : s.part f := ⟨x,x,⟨b,eq.symm⟩,rfl⟩
    exact ⟨y,hx,hf.injective ((s.picked y).trans eq)⟩

theorem readback (x : (s.restrict hf e).src) :
    f ((s.restrict hf e).read x) = s.read ⟨x,s.inside x.property⟩ := s.picked x

theorem cut (hg : IsClosedEmbedding g) (a : g ⁻¹' K = U) (cover : range f ∪ range g = univ) :
    (s.restrict hf e).src ∪ (s.restrict hg a).src = s.src := by
  refine subset_antisymm (union_subset (fun _ h => s.inside h) (fun _ h => s.inside h)) ?_
  intro x hx
  rcases cover.symm.subset (mem_univ (s.read ⟨x,hx⟩)) with h|h
  · exact .inl ⟨⟨x,hx⟩,h,rfl⟩
  exact .inr ⟨⟨x,hx⟩,h,rfl⟩

#print axioms restrict
#print axioms cut

end Diao.Source
end
