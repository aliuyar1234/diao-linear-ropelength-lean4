module

public import Diao.Stage
public import Diao.Deform

/-!
Disjoint circle coordinates on each socket, at every signed transverse
level. The coordinate on the inner rim can vary with the level.
-/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao

open Rack

namespace Flanges

variable {I X : Type} (s : I → Set X)

def which : Surface s → Option I := Quot.lift
  (Sum.elim (fun _ => none) (fun z => if z.2.2 = 0 then none else some z.1)) (by
    rintro _ _ ⟨i,p⟩; simp)

lemma which_end (i p) : which s (collar s i p 1) = some i := by
  change (if (1:unitInterval) = 0 then none else some i) = _
  simp

def project : Surface s → X := Quot.lift
  (Sum.elim id (fun z => z.2.1.val)) (by rintro _ _ ⟨_,_⟩; rfl)

lemma marked_end (K : Set X) (i p) : collar s i p 1 ∈ extend s K ↔ p.val ∈ K := by
  constructor
  · rintro (⟨y,hy,e⟩|hit)
    · have eq : y = p.val := congrArg (project s) e
      exact eq ▸ hy
    obtain ⟨j,⟨q,t⟩,hq,e⟩ := mem_iUnion.mp hit
    have eq : q.val = p.val := congrArg (project s) e
    exact eq ▸ hq
  exact fun h => .inr (mem_iUnion.mpr ⟨i,(p,1),h,rfl⟩)

end Flanges

namespace Score

variable {R : ℕ} {h : Gate → ℕ} (s : Score h R)

theorem hausdorff : T2Space s.Bundle := by
  let _ := s.compact
  let w := s.mounted ⟨false,true⟩ (fun _ => ⟨false,true⟩)
  have inj : Injective fun x => w.paint (x,center) := fun _ _ eq => (Prod.mk.inj (w.emb.injective eq)).1
  exact ((w.emb.continuous.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding inj).isEmbedding.t2Space

theorem base_cont (i) : Continuous (s.base i) := by
  rcases i with a|⟨l,b⟩
  · have cont : Continuous (s.plate.lip s.P a) :=
      continuous_quot_mk.comp (continuous_inr.comp (continuous_sigmaMk.comp
        (continuous_id.prodMk continuous_const)))
    exact continuous_inl.comp (cont.comp (s.plate.hinge_continuous s.P a))
  exact continuous_inr.comp (continuous_sigmaMk.comp (continuous_fst.prodMk continuous_const))

theorem base_index {i j} (x : Cuff (s.count i)) (y : Cuff (s.count j))
    (e : s.base i x = s.base j y) : i = j := by
  rcases i with a|⟨l,b⟩ <;> rcases j with v|⟨m,c⟩
  · have eq := congrArg (Flanges.which (s.plate.feet s.P)) (Sum.inl.inj e)
    simp only [lip,Flanges.which_end,Option.some.injEq] at eq
    rw [eq]
  · cases e
  · cases e
  obtain rfl : l = m := (Sigma.mk.inj (Sum.inr.inj e)).1
  have eq : Bypass.atEnd b = Bypass.atEnd c :=
    (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2)).2
  cases b <;> cases c <;> simp [Bypass.atEnd] at eq ⊢

theorem base_inj (i) (u : Depth) : Injective fun x => s.base i (x,u) := by
  rcases i with a|⟨l,b⟩ <;> intro x y e
  · have eq := congrArg (Flanges.project (s.plate.feet s.P)) (Sum.inl.inj e)
    have same : s.plate.hinge s.P a x u = s.plate.hinge s.P a y u := Subtype.ext eq
    exact (s.plate.hinge_read s.P a x u).symm.trans
      ((congrArg (fun p => (s.plate.reference s.P).read a p u) same).trans
        (s.plate.hinge_read s.P a y u))
  exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2)).1

theorem base_range (i) (u : Depth) : range (fun x => s.base i (x,u)) = s.cuff i := by
  apply subset_antisymm (range_subset_iff.mpr fun x => s.base_in i _)
  rcases i with a|⟨l,b⟩
  · rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    let T := s.plate.reference s.P
    refine ⟨T.read a p u,congrArg (Sum.inl ∘ s.plate.lip s.P a) ((T.bijective_read a u).1 ?_)⟩
    exact s.plate.hinge_read s.P a _ u
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨x,rfl⟩

theorem base_mark (i) (x) : s.base i (x,center) ∈ s.sketch ↔ x ∈ range label := by
  rcases i with a|⟨l,b⟩
  · change s.plate.lip s.P a (s.plate.hinge s.P a x center) ∈ s.plate.drawing s.P ↔ _
    rw [lip,drawing,Flanges.marked_end]
    exact ((s.plate.reference s.P).read_mark a _).symm.trans
      (iff_of_eq (congrArg (· ∈ range label) (s.plate.hinge_read s.P a x center)))
  rfl

abbrev Members (g) := {i // s.gate i = g}
abbrev Beads (g) := Σ i : s.Members g, Cuff (s.count i.val)

def bead (g) (p : s.Beads g) : s.socket g × Depth :=
  (⟨s.base p.1.val p.2,mem_iUnion.mpr ⟨p.1,s.base_in _ _⟩⟩,p.2.2)

theorem bead_bij (g) : Bijective (s.bead g) := by
  constructor
  · rintro ⟨i,x,u⟩ ⟨j,y,v⟩ e
    obtain ⟨e,rfl⟩ := Prod.mk.inj e
    have same := congrArg Subtype.val e
    obtain rfl : i = j := Subtype.ext (s.base_index _ _ same)
    obtain rfl : x = y := s.base_inj _ u same
    rfl
  rintro ⟨⟨p,hp⟩,u⟩
  obtain ⟨i,hp⟩ := mem_iUnion.mp hp
  obtain ⟨x,rfl⟩ := (s.base_range i.val u).symm.subset hp
  exact ⟨⟨i,x,u⟩,rfl⟩

def beads (g) : s.Beads g ≃ₜ s.socket g × Depth := by
  let _ := s.hausdorff
  let _ : ∀ i : s.Members g, CompactSpace (Label (s.count i.val)) := fun i => by
    let _ : Fact (0 < Belt.period (s.count i.val)) := ⟨Belt.pos _⟩
    unfold Label; infer_instance
  have cont : Continuous (s.bead g) := continuous_sigma_iff.mpr fun i =>
    ((s.base_cont i.val).subtype_mk _).prodMk continuous_snd
  exact (Equiv.ofBijective _ (s.bead_bij g)).toHomeomorphOfContinuousClosed cont cont.isClosedMap

theorem compact_surface : CompactSpace (Flanges.Surface s.socket) := by
  let _ := s.compact
  let _ := s.hausdorff
  have comp (i) : IsCompact (s.cuff i) := by
    let _ : Fact (0 < Belt.period (s.count i)) := ⟨Belt.pos _⟩
    rw [← s.base_range i center]
    exact isCompact_range ((s.base_cont i).comp (continuous_id.prodMk continuous_const))
  let _ : ∀ g, CompactSpace (s.socket g) := fun g => isCompact_iff_compactSpace.mp
    (isCompact_iUnion (fun i : s.Members g => comp i.val))
  unfold Flanges.Surface; infer_instance

#print axioms base_range
#print axioms base_mark
#print axioms bead_bij
#print axioms compact_surface

end Score
end Diao
end
