module

public import Diao.Panel

/-!
Read the finite data on a planar cut. No speed, differentiability, or
agreement of parametrizations on the gaps between marks is assumed.
The three probes also work on an unmarked circle.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao

open Surgery (Sphere)

variable {D : Diagram} {g : D.Guard} {R : ℕ}

theorem Fringe.reading {n m k : ℕ} {U : Set Sphere} {r : Tape}
    (a : Fringe D n U r k) (d : Label m ≃ₜ Label m) {p : Sphere} {z : Label m}
    (given : r k p ⟨m,z⟩) : ∃ f : Label m → Sphere, IsEmbedding f ∧ range f = U ∧
      ∀ x y, r k x ⟨m,d y⟩ ↔ x = f y := by
  obtain ⟨_,_,e⟩ := (a.names _ _).mp given
  obtain rfl : m = n := (Sigma.mk.inj e).1
  refine ⟨a.edge ∘ d,a.emb.isEmbedding.comp d.isEmbedding,
    (d.surjective.range_comp _).trans a.full,fun x y => ?_⟩
  rw [a.names]
  constructor
  · rintro ⟨t,eq,h⟩
    exact eq.trans (congrArg a.edge (sigma_mk_injective h).symm)
  exact fun h => ⟨d y,h,rfl⟩

namespace Material

structure Picture (f : Gate → Material g) (s : Score (widths f) R) where
  pan : s.Panel → Sphere
  emb : IsEmbedding pan
  over : (f (some false)).U ∪ (f (some true)).U ∪ range pan = (f none).U
  narrow : ∀ b, Disjoint (interior (f (some b)).U) (range pan)
  ink : ∀ x, pan x ∈ D.upper '' D.knot ↔ x ∈ s.tracks
  rim : ∀ i, pan '' s.outline i = (f (s.gate i)).rim (s.serial i)
  placed : ∀ i j, (f (s.gate i)).r (s.rank i) (pan (s.dot i j)) ⟨s.count i,s.dial i (label j)⟩
  probes : ∀ i, ∃ a b c : ℝ, a < b ∧ b < c ∧ c < a+Belt.period (s.count i) ∧
    (f (s.gate i)).r (s.rank i) (pan (s.probe i ⟨-1/2,by constructor <;> norm_num⟩))
      ⟨s.count i,s.dial i a⟩ ∧
    (f (s.gate i)).r (s.rank i) (pan (s.probe i ⟨-3/8,by constructor <;> norm_num⟩))
      ⟨s.count i,s.dial i b⟩ ∧
    (f (s.gate i)).r (s.rank i) (pan (s.probe i ⟨-1/4,by constructor <;> norm_num⟩))
      ⟨s.count i,s.dial i c⟩

namespace Picture

variable {f : Gate → Material g} {s : Score (widths f) R} (p : Picture f s)

def sheet := p.pan ∘ s.flatten

theorem read (i) : ∃ u : Label (s.count i) → Sphere, IsEmbedding u ∧
    range u = range (p.sheet ∘ s.point i) ∧ Likewise u (p.sheet ∘ s.point i) ∧
    (∀ j, u (label j) = p.sheet (s.point i (label j))) ∧
    ∀ x, (f (s.gate i)).r (s.rank i) (u x) ⟨s.count i,s.dial i x⟩ := by
  obtain ⟨a,b,c,lt,le,gap,h₁,h₂,h₃⟩ := p.probes i
  obtain ⟨u,hu,full,tick⟩ := ((f _).names (s.serial i)).reading (s.dial i) h₁
  refine ⟨u,hu,?_,?_,fun j => ((tick _ _).mp (p.placed i j)).symm,fun x => (tick _ _).mpr rfl⟩
  · rw [full,← p.rim,s.outline_eq,← range_comp]; rfl
  obtain ⟨a',mono,span,at_t⟩ := s.orient i
  refine ⟨a,b,c,a' (-1/2),a' (-3/8),a' (-1/4),lt,le,gap,mono (by norm_num),mono (by norm_num),span,?_,?_,?_⟩
  · exact ((tick _ _).mp h₁).symm.trans (congrArg p.pan
      (at_t ⟨-1/2,by constructor <;> norm_num⟩)).symm
  · exact ((tick _ _).mp h₂).symm.trans (congrArg p.pan
      (at_t ⟨-3/8,by constructor <;> norm_num⟩)).symm
  exact ((tick _ _).mp h₃).symm.trans (congrArg p.pan
    (at_t ⟨-1/4,by constructor <;> norm_num⟩)).symm

theorem stencil : ∃ e : Stencil f s, ∀ b u, e.sheet (s.address b u) = p.sheet (s.address b u) := by
  choose v emb hit sense mark name using p.read
  have incl : IsEmbedding p.sheet := p.emb.comp s.flatten.isEmbedding
  obtain ⟨d,hd,bij,ink,edge⟩ := s.adjust incl emb hit sense mark
  have ran : range (p.sheet ∘ d) = range p.pan :=
    (bij.2.range_comp p.sheet).trans (s.flatten.surjective.range_comp _)
  have path (x) : p.sheet (d x) ∈ D.upper '' D.knot ↔ x ∈ s.path :=
    (p.ink _).trans ((s.tracks_iff _).trans (ink x))
  have tick (i x) : (f (s.gate i)).r (s.rank i) (p.sheet (d (s.point i x))) ⟨s.count i,s.dial i x⟩ :=
    (edge i x).symm ▸ name i x
  refine ⟨⟨p.sheet ∘ d,incl.continuous.comp hd,incl.injective.comp bij.1,ran.symm ▸ p.over,
    fun b => ran.symm ▸ p.narrow b,path,tick⟩,?_⟩
  have fixed (i j) : p.sheet (d (s.point i (label j))) = p.sheet (s.point i (label j)) :=
    (edge _ _).trans (mark i j)
  rintro b (⟨l,i⟩|⟨l,i⟩)
  · exact fixed (.inl (.inr l)) (s.block l b i)
  exact fixed (.inr (l,true)) i

#print axioms read
#print axioms stencil

end Picture
end Material
end Diao
end
