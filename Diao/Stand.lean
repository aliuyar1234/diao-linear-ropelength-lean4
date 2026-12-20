module

public import Diao.Concourse

/-!
Index the gates by their actual windows. Each socket is occupied by a
whole section, even if it has no marks. The incoming and outgoing sites
need only be spaced in the first coordinate of their respective planes.
-/

@[expose] public section

open Set hiding center
open Function Topology

noncomputable section
namespace Diao

open Rack Gate

variable {D w : ℝ} {X I : Type} [TopologicalSpace X]

structure Port (w : ℝ) where
  g : Gate
  site : ℝ × ℝ
  n : ℕ
  panel : Patch n (2*w)

def Port.point (p : Port w) (x : Label p.n) (u : Depth) := p.site + p.panel.map (x,u)

structure Stand (D w : ℝ) (I X : Type) [TopologicalSpace X] where
  port : I → Port w
  rim : I → Set X
  ink : Set X
  paint : X × Depth → Space
  emb : IsClosedEmbedding paint
  inside : range paint ⊆ court D w
  pipes : Pipes ((fun x => paint (x,center)) '' ink)
  fit : ∀ i u, (fun p => paint (p,u)) '' rim i =
    range (fun x => put D w (port i).g ((port i).point x u) 0)
  hits : ∀ i j, put D w (port i).g ((port i).point (label j) center) 0 ∈
    (fun x => paint (x,center)) '' ink
  near : ∀ g q t, lane D g q → -1 < t → t ≤ 0 →
    put D w g q t ∈ (fun x => paint (x,center)) '' ink →
    ∃ i, (port i).g = g ∧ ∃ j, (port i).point (label j) center = q

namespace Stand

variable (S : Stand D w I X)

def wire := (fun x => S.paint (x,center)) '' S.ink

theorem collared : Collared D w S.wire := by
  intro g q t l a b h
  obtain ⟨i,rfl,j,rfl⟩ := S.near g q t l a b h
  exact S.hits i j

abbrev Group (g : Gate) := {i // (S.port i).g = g}

def socket (g : Gate) := ⋃ i : S.Group g, S.rim i.val

theorem section_at (g : Gate) (u : Depth) :
    (fun x => S.paint (x,u)) '' S.socket g =
      ⋃ i : S.Group g, range (fun x => put D w g ((S.port i).point x u) 0) := by
  rw [socket,image_iUnion]; apply iUnion_congr; intro i
  rw [S.fit,i.property]

variable [Finite I]

structure Schedule (S : Stand D w I X) where
  target : I → ℝ × ℝ
  level : I → ℝ
  span : Gate → ℝ
  length : ∀ g, 5*D ≤ span g
  large : 1000 ≤ w
  wide : 1000*w ≤ D
  room : ∀ g, Throw D w (5*D) (if g = none then D/8 else 5*D)
    (fun i : S.Group g => (S.port i).site) (fun i => target i) (fun i => level i)

namespace Schedule

variable {S} (A : Schedule S)

def bank (g : Gate) : Avenue D w g where
  I := S.Group g
  finite := inferInstance
  n i := (S.port i).n
  panels i := (S.port i).panel
  a i := (S.port i).site
  b i := A.target i
  z i := A.level i
  span := A.span g
  length := A.length g
  large := A.large
  wide := A.wide
  fits := A.room g

def join : Concourse S.socket S.ink A.bank where
  block := S.paint
  emb := S.emb
  inside := S.inside
  pipes := S.pipes
  straight := S.collared
  fit g u := by
    rw [S.section_at]
    ext y; constructor
    · intro h
      obtain ⟨i,x,rfl⟩ := mem_iUnion.mp h
      exact ⟨⟨i,x⟩,(A.bank g).zero _ _⟩
    rintro ⟨⟨i,x⟩,rfl⟩
    exact mem_iUnion.mpr ⟨i,x,((A.bank g).zero ⟨i,x⟩ u).symm⟩
  marks g := by
    apply Subset.antisymm
    · rintro q ⟨l,h⟩
      obtain ⟨i,hi,j,rfl⟩ := S.near g q 0 l (by norm_num) le_rfl h
      exact (A.bank g).marks.symm.subset ⟨⟨⟨i,hi⟩,label j⟩,⟨j,rfl⟩,rfl⟩
    intro q h
    refine ⟨h.1,?_⟩
    obtain ⟨⟨⟨i,hi⟩,x⟩,⟨j,hj⟩,rfl⟩ := (A.bank g).marks.subset h
    change Fin (S.port i).n at j
    change label j = x at hj
    subst x; change (S.port i).g = g at hi; subst g
    exact S.hits i j

theorem installed [CompactSpace X] : IsClosedEmbedding A.join.mount.sew ∧
    range A.join.mount.sew = range S.paint ∪ ⋃ g, range (A.bank g).ride ∧
    (fun p => A.join.mount.sew (p,center)) '' Flanges.extend S.socket S.ink =
      S.wire ∪ ⋃ g, (A.bank g).wire ∧ Pipes (S.wire ∪ ⋃ g, (A.bank g).wire) := by
  refine ⟨A.join.embedded,A.join.area,A.join.trace,?_⟩
  have h := A.join.controlled
  rw [A.join.trace] at h; exact h

end Schedule

end Stand

#print axioms Stand.collared
#print axioms Stand.Schedule.installed

end Diao
end
