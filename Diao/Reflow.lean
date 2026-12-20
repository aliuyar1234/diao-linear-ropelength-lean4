module

public import Diao.Resize

/-!
Remove all dependence of a cut on the size of the physical outlets. We
get the same point in the original board for every label, not only the
same marked set, and the same index for every inherited end.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao

theorem Likewise.comp {X Y : Type} {n : ℕ} {f g : Label n → X} (h : Likewise f g) (p : X → Y) :
    Likewise (p ∘ f) (p ∘ g) := by
  obtain ⟨a,b,c,q,r,s,l,m,n,x,y,z,i,j,k⟩ := h
  exact ⟨a,b,c,q,r,s,l,m,n,x,y,z,congrArg p i,congrArg p j,congrArg p k⟩

namespace Score.Room

variable {h : Gate → ℕ} {R S : ℕ} {s : Score h R}
  (w : s.Room S) (e : s.plate.Respace w.resize.plate)

theorem same (i : s.PortID) : range (w.resize.point i) = range (w.changeGrid e ∘ s.point i) := by
  rcases i with a|⟨l,b⟩
  · change range (Sum.inl ∘ w.resize.plate.ringAt w.resize.P a) =
      range (Sum.inl ∘ (e.skins s.P w.row ∘ s.plate.ringAt s.P a))
    rw [range_comp,range_comp (g := Sum.inl)]
    exact congrArg (fun X => (Sum.inl '' X : Set w.resize.Board)) (e.rings s.P w.row a).symm
  rfl

theorem same_dir (i : s.PortID) : Likewise (w.resize.point i) (w.changeGrid e ∘ s.point i) := by
  rcases i with a|⟨l,b⟩
  · exact (e.orientation s.P w.row a).symm.comp Sum.inl
  exact Likewise.refl _

theorem at_label (i : s.PortID) (j) :
    w.resize.point i (label j) = w.changeGrid e (s.point i (label j)) := by
  rcases i with a|⟨l,b⟩
  · apply congrArg Sum.inl
    apply (w.resize.plate.slate w.resize.P).injective
    apply Subtype.ext
    exact ((e.square s.P w.row _).trans (w.letters e a j)).symm
  rfl

theorem reflow : ∃ F : w.resize.Board ≃ₜ s.Board,
    (∀ x, F x ∈ s.path ↔ x ∈ w.resize.path) ∧ ∀ i y, F (w.resize.point i y) = s.point i y := by
  obtain ⟨e⟩ := w.available
  obtain ⟨d,cd,bij,ink,edge⟩ := s.adjust (w.changeGrid e).isEmbedding
    (f := w.resize.point) w.resize.point_emb (w.same e) (w.same_dir e) (w.at_label e)
  obtain ⟨u,_⟩ := s.unroll
  let _ := s.compact_surface
  let _ : CompactSpace s.Board := u.compactSpace
  let F := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ((w.changeGrid e).bijective.comp bij))
    ((w.changeGrid e).continuous.comp cd)
  refine ⟨F.symm,?_,fun i y => F.symm_apply_eq.mpr (edge i y).symm⟩
  intro x
  obtain ⟨z,rfl⟩ := F.surjective x
  rw [F.symm_apply_apply]
  exact ((w.path e _).trans (ink _)).symm

#print axioms reflow

end Score.Room
end Diao
end
