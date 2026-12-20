module

public import Diao.Spur

/-!
Use one source chart for the full surface of the connector. Cutting its
top collar produces exactly the two charts needed by `Casting`, without
any extension hypothesis on the change of coordinates between them.
-/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao

open Rack Flanges

variable {C : Set Space}

namespace Source

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {K : Set A} {T : Set B}
  (s : Source C K) {f : B → A} (hf : IsClosedEmbedding f) (e : f ⁻¹' K = T)

def labelAt (x : Space) (a : A) := ∃ hx : x ∈ s.src, s.read ⟨x,hx⟩ = a

theorem label_restrict (x : Space) (b : B) :
    (s.restrict hf e).labelAt x b ↔ s.labelAt x (f b) := by
  constructor
  · rintro ⟨hx,rfl⟩
    exact ⟨_,(s.readback hf e ⟨x,hx⟩).symm⟩
  rintro ⟨hx,eq⟩
  have mem : x ∈ (s.restrict hf e).src := ⟨⟨x,hx⟩,⟨b,eq.symm⟩,rfl⟩
  exact ⟨mem,hf.injective ((s.readback hf e ⟨x,mem⟩).trans eq)⟩

end Source

namespace Concourse

variable {D w : ℝ} {X : Type} [TopologicalSpace X] [CompactSpace X]
  {s : Gate → Set X} {K : Set X} {r : ∀ g, Avenue D w g}
  (c : Concourse s K r) (F : CoreSource C s K)

def core := F.restrict c.core_embedded (lower_marks s K)
def outer := F.restrict c.spur_embedded c.spur_marks

theorem all : (c.core F).src ∪ (c.outer F).src = F.src :=
  F.cut c.core_embedded (lower_marks s K) c.spur_embedded c.spur_marks c.cover

theorem split : c.Aligned (c.core F) (c.outer F) := by
  have eq₁ := F.readback c.core_embedded (lower_marks s K)
  have eq₂ := F.readback c.spur_embedded c.spur_marks
  constructor
  · intro x e
    let z := (c.outer F).read x
    have h : lower s (c.edge none z.1.1 z.2) = c.spur z := (c.overlaps _ _).mpr ⟨e,rfl⟩
    exact ⟨⟨x,F.inside x.property⟩,⟨_,h.trans (eq₂ x)⟩,rfl⟩
  intro x hx hy
  have touch := (c.overlaps _ _).mp ((eq₁ ⟨x,hx⟩).trans (eq₂ ⟨x,hy⟩).symm)
  exact ⟨touch.1,(congrArg c.mount.sew touch.2).trans (c.edge_end _ _ _)⟩

theorem side_label (i : Bool) (p x u) :
    (c.core F).labelAt p (c.edge (some i) x u) ↔ F.labelAt p (c.edge (some i) x u) :=
  F.label_restrict c.core_embedded (lower_marks s K) p _

theorem top_label (p x u) : (c.outer F).labelAt p ((x,1),u) ↔ F.labelAt p (c.edge none x u) := by
  rw [outer,F.label_restrict,c.spur_end]

end Concourse

#print axioms Concourse.all
#print axioms Concourse.split
#print axioms Concourse.top_label

end Diao
end
