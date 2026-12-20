module

public import Diao.Hem
public import Diao.Paper

/-!
The two successive quotient surfaces used in a cut reduce to the bare
perforated cylinder with its towers and separate bypass annuli. This
identification preserves the *entire* parametrization of every rim.
-/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao

open Rack

variable {R k : ℕ} {D : ℝ} {h : Gate → ℕ}

theorem Flanges.Mount.apart {I X : Type} [TopologicalSpace X] {s : I → Set X} (m : Mount s) :
    Pairwise fun i j => Disjoint (s i) (s j) := by
  intro i j ne
  rw [disjoint_left]
  intro x a b
  exact m.separate i j ne _ _ ((m.join i ⟨x,a⟩ center).trans (m.join j ⟨x,b⟩ center).symm)

theorem Rack.unroll (B : Rack R k D) (P : Ledger R k) :
    ∃ e : B.Hub P ≃ₜ B.skin P 0, (∀ p, (e p).val ∈ B.skeleton P ↔ p ∈ B.drawing P) ∧
      ∀ i p, e (B.lip P i p) = p.val := by
  let _ := B.compact_hub P
  obtain ⟨a⟩ := B.recess P
  exact a.absorb (Homeomorph.refl _) (B.reference P).rig.apart (fun _ => Iff.rfl)
    (fun _ => Iff.rfl)

namespace Score

variable (s : Score h R)

abbrev Outer := Σ l, Label (s.n l) × unitInterval
abbrev Board := s.plate.skin s.P 0 ⊕ s.Outer

def path : Set s.Board := {x | Sum.elim (fun p => p.val ∈ s.plate.skeleton s.P)
  (fun z : s.Outer => z.2.1 ∈ range label) x}

def point : ∀ i, Label (s.count i) → s.Board
  | .inl a, x => .inl (s.plate.hinge s.P a x center).val
  | .inr (l,b), x => .inr ⟨l,x,Bypass.atEnd b⟩

def edge : Set s.Board := {x | Sum.elim (fun p => ∃ i, p ∈ s.plate.feet s.P i)
  (fun z : s.Outer => z.2.2 = 0 ∨ z.2.2 = 1) x}

theorem rim_union (z : s.Board) : z ∈ s.edge ↔ ∃ i, z ∈ range (s.point i) := by
  constructor
  · rcases z with p|⟨l,x,t⟩
    · change (∃ i, p ∈ s.plate.feet s.P i) → _
      rintro ⟨i,v⟩
      let f : s.plate.Foot s.P i := ⟨p,v⟩
      let fan := s.plate.reference s.P
      let x := fan.read i f center
      have e : s.plate.hinge s.P i x center = f :=
        (fan.bijective_read i center).1 (s.plate.hinge_read s.P i x center)
      exact ⟨.inl i,x,congrArg (Sum.inl ∘ Subtype.val) e⟩
    change t = 0 ∨ t = 1 → _
    rintro (rfl|rfl)
    · exact ⟨.inr (l,false),x,rfl⟩
    exact ⟨.inr (l,true),x,rfl⟩
  rintro ⟨i|⟨l,b⟩,x,rfl⟩
  · exact ⟨i,(s.plate.hinge s.P i x center).property⟩
  cases b; exact .inl rfl; exact .inr rfl

theorem unroll : ∃ d : s.Paper ≃ₜ s.Board,
    (∀ p, d p ∈ s.path ↔ p ∈ s.lines) ∧ (∀ i x, d (s.border i x) = s.point i x) := by
  obtain ⟨j,ink,hit⟩ := s.plate.unroll s.P
  let e := j.sumCongr (Homeomorph.refl s.Outer)
  have v (i x) : e (s.base i (x,center)) = s.point i x := by
    rcases i with a|⟨l,b⟩
    · exact congrArg Sum.inl (hit a _)
    rfl
  have rim (y) : e y ∈ s.edge ↔ ∃ g, y ∈ s.socket g := by
    rw [s.rim_union]
    constructor
    · rintro ⟨i,x,eq⟩
      exact ⟨s.gate i,(e.injective ((v i x).trans eq)) ▸ (s.joint i (x,center)).property⟩
    rintro ⟨g,m⟩
    obtain ⟨i,u⟩ := mem_iUnion.mp m
    obtain ⟨x,rfl⟩ := (s.base_range i.val center).symm.subset u
    exact ⟨i.val,x,(v _ _).symm⟩
  have mark (y) : e y ∈ s.path ↔ y ∈ s.sketch := by
    rcases y with y|y; exact ink y; rfl
  have separate : Pairwise fun i j => Disjoint (s.socket i) (s.socket j) := by
    intro g h ne
    rw [disjoint_left]
    intro p a b
    obtain ⟨i,hi⟩ := mem_iUnion.mp a
    obtain ⟨j,hj⟩ := mem_iUnion.mp b
    obtain ⟨x,hx⟩ := (s.base_range i.val center).symm.subset hi
    obtain ⟨y,hy⟩ := (s.base_range j.val center).symm.subset hj
    exact ne (i.property.symm.trans ((congrArg s.gate (s.base_index _ _ (hx.trans hy.symm))).trans j.property))
  obtain ⟨w⟩ := s.plate.recess s.P
  let c : Recess s.edge s.path := w.sum
    (Recess.sigma (Z := fun l => Label (s.n l) × unitInterval)
      (fun l => Recess.sleeve (range (label (n := s.n l)))))
  let _ := s.compact_surface
  obtain ⟨d,ok,at_end⟩ := c.absorb e separate rim mark
  exact ⟨d,ok,fun i x => (at_end _ (s.joint i (x,center))).trans (v i x)⟩

#print axioms unroll

end Score
end Diao
end
