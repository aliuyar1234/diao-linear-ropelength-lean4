module

public import Diao.Retile

/-!
Cutting takes place on an ordinary square cylinder with open square holes
and on a disjoint family of product annuli. The data at a boundary circle
will consist of all its marks and three samples in a prescribed order.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Score

open Rack

variable {h : Gate → ℕ} {R : ℕ} (s : Score h R)

abbrev Panel := s.plate.field s.P ⊕ s.Outer

def flatten : s.Board ≃ₜ s.Panel :=
  (s.plate.slate s.P).sumCongr (Homeomorph.refl _)

def tracks : Set s.Panel := {x | Sum.elim (fun p => p.val ∈ s.plate.strokes s.P)
  (fun z : s.Outer => z.2.1 ∈ range label) x}

theorem tracks_iff (x) : s.flatten x ∈ s.tracks ↔ x ∈ s.path := by
  cases x with
  | inl p => exact s.plate.slate_path s.P p
  | inr => rfl

def outline : s.PortID → Set s.Panel
  | .inl a => Sum.inl '' {p | p.val ∈ s.plate.boundary s.P a}
  | .inr (l,b) => range (fun x => .inr ⟨l,x,Bypass.atEnd b⟩)

theorem outline_eq (i) : s.outline i = range (s.flatten ∘ s.point i) := by
  rcases i with a|⟨l,b⟩
  · let B := s.plate
    have ring : {p : B.field s.P | p.val ∈ B.boundary s.P a} =
        range (B.slate s.P ∘ B.ringAt s.P a) := by
      ext q
      obtain ⟨x,rfl⟩ := (B.slate s.P).surjective q
      rw [range_comp,(B.slate s.P).injective.mem_set_image,B.ring_iff]; rfl
    change Sum.inl '' _ = range (Sum.inl ∘ (B.slate s.P ∘ B.ringAt s.P a))
    rw [range_comp,ring]
  rfl

def dot (i) (j : Fin (s.count i)) : s.Panel := s.flatten (s.point i (label j))

theorem in_field (a) {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (-1/4)) :
    s.plate.sample s.P a t ∈ s.plate.field s.P := by
  obtain ⟨f,_,_,hit⟩ := s.plate.samples s.P a
  rw [← hit t ht]
  exact Subtype.property _

def probe : s.PortID → Icc (-1/2:ℝ) (-1/4) → s.Panel
  | .inl a, t => .inl ⟨s.plate.sample s.P a t,s.in_field a t.property⟩
  | .inr (l,b), t => .inr ⟨l,((t.val*Belt.period (s.n l)) : ℝ),Bypass.atEnd b⟩

theorem orient (i) : ∃ f : ℝ → ℝ, StrictMono f ∧
    f (-1/4) < f (-1/2) + Belt.period (s.count i) ∧
    ∀ t, s.flatten (s.point i (f t.val)) = s.probe i t := by
  rcases i with a|⟨l,b⟩
  · obtain ⟨f,hf,gap,hit⟩ := s.plate.samples s.P a
    exact ⟨f,hf,gap,fun t => congrArg Sum.inl (Subtype.ext (hit t t.property))⟩
  have pos := Belt.pos (s.n l)
  refine ⟨fun t => t*Belt.period (s.n l),fun _ _ h => mul_lt_mul_of_pos_right h pos,?_,fun _ => rfl⟩
  change (-1/4:ℝ)*Belt.period (s.n l) < -1/2*Belt.period (s.n l) + Belt.period (s.n l)
  linarith

#print axioms tracks_iff
#print axioms outline_eq
#print axioms orient

end Diao.Score
end
