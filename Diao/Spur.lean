module

public import Diao.Halves

/-!
The label on a whole terminal annulus is recovered at its signed depth.
Thus the input for the last journey can be read off the original flange;
there is no additional assumption on the change of coordinates at the joint.
-/

@[expose] public section

open Set hiding center
open Function Topology

noncomputable section
namespace Diao

open Rack Flanges

theorem in_midset {A : Type} {T : Set A} {x : A} {u : Depth} :
    (x,u) ∈ midset T ↔ x ∈ T ∧ u = center := by
  constructor
  · rintro ⟨y,hy,e⟩; cases e; exact ⟨hy,rfl⟩
  rintro ⟨hx,rfl⟩; exact ⟨_,hx,rfl⟩

namespace Flanges

variable {X : Type} (s : Gate → Set X)

theorem lower_marks (K : Set X) : lower s ⁻¹' midset (extend s K) = midset (extend s K) := by
  ext ⟨x,u⟩
  change (changeTime s first first0 x,u) ∈ midset (extend s K) ↔ _
  rw [in_midset,in_midset,extended,extended]
  induction x using Quot.inductionOn with | _ x =>
  rcases x with y|⟨g,p,t⟩ <;> rfl

end Flanges

namespace Concourse

variable {D w : ℝ} {X : Type} [TopologicalSpace X] {s : Gate → Set X} {K : Set X}
  {r : ∀ g, Avenue D w g} (c : Concourse s K r)

def locate (g) (x : (r g).Ring) (u) := ((c.bij g u).surjective x).choose

theorem located (g) (x : (r g).Ring) (u) : c.read g (c.locate g x u) u = x :=
  ((c.bij g u).surjective x).choose_spec

theorem recover (g) (p : s g) (u) : c.locate g (c.read g p u) u = p :=
  (c.bij g u).injective (c.located _ _ _)

def edge (g) (x : (r g).Ring) (u : Depth) := (collar s g (c.locate g x u) 1,u)

theorem edge_end (g x u) : c.mount.sew (c.edge g x u) = (r g).endAt x u := by
  change (r g).ride ((c.read _ (c.locate _ x u) u,1),u) = _
  rw [c.located]; rfl

def unload (z : Runway (r none)) : Tail s := ((c.locate none z.1.1 z.2,z.1.2),z.2)

def spur := upper s ∘ c.unload

theorem cover : range (lower s) ∪ range c.spur = univ := by
  have onto : Surjective c.unload := by
    rintro ⟨⟨p,t⟩,u⟩
    exact ⟨((c.read none p u,t),u),Prod.ext (Prod.ext (c.recover none p u) rfl) rfl⟩
  rw [spur,onto.range_comp,both]

theorem overlaps (x y) : lower s x = c.spur y ↔
    y.1.2 = 0 ∧ x = c.edge none y.1.1 y.2 := touch s x (c.unload y)

theorem spur_end (x u) : c.spur ((x,1),u) = c.edge none x u := by
  change (collar s none (c.locate none x u) (last 1),u) = _
  rw [last1]; rfl

theorem spur_marks : c.spur ⁻¹' midset (extend s K) = inkOn (r none) := by
  ext ⟨⟨x,t⟩,u⟩
  change (collar s none (c.locate none x u) (last t),u) ∈ midset (extend s K) ↔
    ((x,t),u) ∈ midset {p : (r none).Ring × unitInterval | (r none).lines p.1}
  rw [in_midset,in_midset,extended]
  refine and_congr_left fun e => ?_
  subst u
  change (c.locate none x center).val ∈ K ↔ (r none).lines x
  rw [← c.matched,c.located]

variable [CompactSpace X]

include c in
theorem core_embedded : IsClosedEmbedding (lower s) := by
  let _ := c.compact_socket
  let _ := c.embedded.isEmbedding.t2Space
  exact (cont_lower s).isClosedEmbedding (lower_inj s)

theorem spur_embedded : IsClosedEmbedding c.spur := by
  apply IsClosedEmbedding.of_comp c.embedded.isEmbedding
  have eq : c.mount.sew ∘ c.spur = (r none).ride ∘
      (fun z : Runway (r none) => ((z.1.1,last z.1.2),z.2)) := by
    funext z
    change (r none).ride ((c.read _ (c.locate _ z.1.1 z.2) z.2,last z.1.2),z.2) = _
    rw [c.located]; rfl
  rw [eq]
  apply (r none).embedded.comp
  refine Continuous.isClosedEmbedding ?_ ?_
  · unfold last; fun_prop
  rintro ⟨⟨x,t⟩,u⟩ ⟨⟨y,v⟩,w⟩ eq
  obtain ⟨a,rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl,e⟩ := Prod.mk.inj a
  have h : (1+(t:ℝ))/2 = (1+(v:ℝ))/2 := congrArg Subtype.val e
  exact Prod.ext (Prod.ext rfl (Subtype.ext (by linarith))) rfl

end Concourse

#print axioms Concourse.cover
#print axioms Concourse.overlaps
#print axioms Concourse.spur_marks
#print axioms Concourse.spur_embedded

end Diao
end
