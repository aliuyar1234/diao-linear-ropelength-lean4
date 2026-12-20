module

public import Diao.Tune
public import Diao.Spherical

/-!
Work in the two-dimensional diagram. A single embedding of the flat
score, with one reading of each boundary, supplies *all* the transverse
charts and all the readings needed for gluing at that cut. No choice of
frame in three-space enters the hypotheses on the surface.
-/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao

open Rack
open Surgery (Sphere)

abbrev NameOnRim := Σ n, Label n
abbrev Tape := ℕ → Sphere → NameOnRim → Prop

def Tag.name (v : Tag) : NameOnRim := ⟨v.1,v.2.1⟩

lemma Tag.eq_iff (v w : Tag) : v = w ↔ v.name = w.name ∧ v.2.2 = w.2.2 := by
  rcases v with ⟨i,x,u⟩; rcases w with ⟨j,y,r⟩
  constructor
  · rintro ⟨⟩; exact ⟨rfl,rfl⟩
  rintro ⟨h,rfl⟩
  obtain rfl : i = j := (Sigma.mk.inj h).1
  obtain rfl : x = y := sigma_mk_injective h
  rfl

def Tape.boundary (r : Tape) (h : ℕ) := {x | ∃ j < h, ∃ v, r j x v}

def Tape.thicken (r : Tape) (D : Diagram) : Roster :=
  fun j x v => r j (D.upper x) v.name ∧ v.2.2 = (D.pin x).2

theorem Tape.sections (r : Tape) (D : Diagram) (h : ℕ) :
    contacts (r.thicken D) h = D.upper ⁻¹' r.boundary h := by
  ext x
  constructor
  · rintro ⟨j,lt,v,hv,_⟩; exact ⟨j,lt,_,hv⟩
  rintro ⟨j,lt,⟨n,y⟩,hy⟩
  exact ⟨j,lt,⟨n,y,(D.pin x).2⟩,hy,rfl⟩

namespace Diagram

variable (D : Diagram) (v : Space → ℝ)

def page : Source (D.resolution v) (D.onSphere v) where
  src := univ
  closed := isClosed_univ
  read x := D.pin x
  cont := D.continuous_pin.comp continuous_subtypeVal
  inj := D.injective_pin.comp Subtype.val_injective
  ink := by
    rw [← D.pin_resolution]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨x,hx,rfl⟩
    rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,trivial⟩,hx,rfl⟩

theorem page_read (x z) : (D.page v).labelAt x z ↔ D.pin x = z :=
  ⟨fun ⟨_,e⟩ => e,fun e => ⟨trivial,e⟩⟩

theorem page_part {A : Type} {f : A → Sphere × Depth} {U : Set Sphere}
    (all : range f = U ×ˢ univ) : (D.page v).part f = D.upper ⁻¹' U := by
  rw [Source.part,all]
  ext x; constructor
  · rintro ⟨y,h,rfl⟩; exact h.1
  exact fun h => ⟨⟨x,trivial⟩,⟨h,trivial⟩,rfl⟩

theorem flat_part {X : Type} (e : X → Sphere) (flat : ∀ x ∈ D.knot, D.upper x ∈ range e → v x = 0) :
    Prod.map e (id : Depth → Depth) ⁻¹' D.onSphere v = midset (e ⁻¹' D.upper '' D.knot) := by
  have zero : D.press 0 = center := Subtype.ext (by simp [press,squash,center])
  ext ⟨y,u⟩
  rw [in_midset]
  constructor
  · rintro ⟨x,hx,eq⟩
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    rw [flat x hx ⟨y,a.symm⟩,zero] at b
    exact ⟨⟨x,hx,a⟩,b.symm⟩
  rintro ⟨⟨x,hx,eq⟩,rfl⟩
  exact ⟨x,hx,Prod.ext eq (by change D.press (v x) = center; rw [flat x hx ⟨y,eq.symm⟩,zero])⟩

end Diagram

namespace Score

variable {R : ℕ} {h : Gate → ℕ} (s : Score h R)

abbrev Paper := Flanges.Surface s.socket
abbrev lines := Flanges.extend s.socket s.sketch
def border (i) (x : Label (s.count i)) := (s.terminal i (x,center)).1

def names (β : s.Reading) (i) (x : Label (s.count i)) := (s.token β i (x,center)).name

structure Flat (D : Diagram) (v : Space → ℝ) (U : Gate → Set Sphere) (r : Gate → Tape) where
  sheet : s.Paper → Sphere
  emb : IsClosedEmbedding sheet
  over : U (some false) ∪ U (some true) ∪ range sheet = U none
  narrow : ∀ b, U (some b) ∩ range sheet ⊆ (r (some b)).boundary (h (some b))
  flat : ∀ x ∈ D.knot, D.upper x ∈ range sheet → v x = 0
  ink : sheet ⁻¹' D.upper '' D.knot = s.lines
  β : s.Reading
  oriented : Oriented (s := s) β
  labelled : ∀ i x w, r (s.gate i) (s.rank i) x w ↔
    ∃ y, x = sheet (s.border i y) ∧ w = s.names β i y

variable {s} {D : Diagram} {v : Space → ℝ} {U : Gate → Set Sphere} {r : Gate → Tape}

namespace Flat

variable (a : s.Flat D v U r)

theorem thick (w : s.Tune) :
    let f := Prod.map a.sheet (id : Depth → Depth) ∘ w.deform.turn
    IsClosedEmbedding f ∧ range f = range a.sheet ×ˢ univ ∧
    f ⁻¹' D.onSphere v = midset s.lines := by
  let _ := s.compact_surface
  refine ⟨((a.emb.continuous.prodMap continuous_id).comp w.deform.turn.continuous).isClosedEmbedding
    ((a.emb.injective.prodMap injective_id).comp w.deform.bijective.1),?_,?_⟩
  · rw [w.deform.bijective.2.range_comp,range_prodMap,range_id]
  rw [preimage_comp,D.flat_part v _ a.flat,a.ink]
  exact w.deform.ink

theorem badge (i x z) : (r (s.gate i)).thicken D (s.rank i) x z ↔
    ∃ y : Cuff (s.count i), D.pin x = (a.sheet (s.border i y.1),y.2) ∧ z = s.token a.β i y := by
  have tag (y : Cuff (s.count i)) : z = s.token a.β i y ↔
      z.name = s.names a.β i y.1 ∧ z.2.2 = y.2 := by
    rw [Tag.eq_iff]
    rcases i with i|⟨l,b⟩
    · rcases y with ⟨x,u⟩
      change z.name = Tag.name ⟨s.P.count i,a.β i (x,u)⟩ ∧ z.2.2 = (a.β i (x,u)).2 ↔ _
      rw [(a.oriented i).uniform x u]; rfl
    rfl
  rw [Tape.thicken,a.labelled]
  constructor
  · rintro ⟨⟨y,hx,e⟩,d⟩
    exact ⟨(y,(D.pin x).2),Prod.ext hx rfl,(tag _).mpr ⟨e,d⟩⟩
  rintro ⟨y,hx,e⟩
  obtain ⟨b,c⟩ := (tag y).mp e
  exact ⟨⟨_,(Prod.mk.inj hx).1,b⟩,c.trans (Prod.mk.inj hx).2.symm⟩

include a in
theorem fills : s.Fills (D.resolution v) (fun g => D.upper ⁻¹' U g) (fun g => (r g).thicken D) := by
  intro α hα
  obtain ⟨w,read⟩ := tune (s := s) hα a.oriented
  obtain ⟨emb,all,ink⟩ := a.thick w
  let F := (D.page v).restrict emb ink
  have src : F.src = D.upper ⁻¹' range a.sheet := D.page_part v all
  refine ⟨F,?_,?_,?_⟩
  · rw [src,← preimage_union,← preimage_union,a.over]
  · intro b
    rw [src,Tape.sections,← preimage_inter]
    exact preimage_mono (a.narrow b)
  intro i x z
  refine (a.badge i x z).trans ?_
  rw [(w.rename i).surjective.exists]
  refine exists_congr fun y => ?_
  rw [read,and_congr_left_iff]
  intro _
  unfold F
  rw [(D.page v).label_restrict emb ink,D.page_read]
  rcases y with ⟨y,u⟩
  rw [comp_apply,w.end_eq]; rfl

end Flat

#print axioms Flat.thick
#print axioms Flat.fills

end Score
end Diao
end
