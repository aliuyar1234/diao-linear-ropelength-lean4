module

public import Diao.Shell

/-!
Adjoin a product extension to each of finitely many disjoint sockets of
a compact surface. Only the **surface** is quotiented. The common signed
depth is a free factor of the final domain. In particular the domain is
specified before choosing an embedding or output layout.
-/

@[expose] public section

open Set hiding center
open Function Topology

noncomputable section
namespace Diao

open Rack

variable {X I : Type} (s : I → Set X)

namespace Flanges

abbrev Stock := X ⊕ Σ i, s i × unitInterval

inductive Weld : Stock s → Stock s → Prop
  | foot (i) (p : s i) : Weld (.inl p.val) (.inr ⟨i,p,0⟩)

abbrev Surface := Quot (Weld s)

def base (x : X) : Surface s := Quot.mk _ (.inl x)

def collar (i) (p : s i) (t : unitInterval) : Surface s := Quot.mk _ (.inr ⟨i,p,t⟩)

theorem zero (i) (p : s i) : collar s i p 0 = base s p := (Quot.sound (.foot i p)).symm

def extend (K : Set X) : Set (Surface s) := base s '' K ∪
  ⋃ i, (fun p : s i × unitInterval => collar s i p.1 p.2) '' {p | (p.1:X) ∈ K}

variable [TopologicalSpace X]

structure Mount where
  block : C(X × Depth,Space)
  tail : ∀ i, C((s i × unitInterval) × Depth,Space)
  core : Injective block
  straight : ∀ i, Injective (tail i)
  join : ∀ i (p : s i) u, tail i ((p,0),u) = block (p,u)
  stop : ∀ i p t u, tail i ((p,t),u) ∈ range block → t = 0
  separate : ∀ i j, i ≠ j → ∀ p q, tail i p ≠ tail j q

namespace Mount

variable {s} (w : Mount s)

def map : C(Stock s,C(Depth,Space)) where
  toFun := Sum.elim w.block.curry (fun z => (w.tail z.1).curry z.2)
  continuous_toFun := w.block.curry.continuous.sumElim
    (continuous_sigma_iff.mpr (fun i => (w.tail i).curry.continuous))

theorem match_foot (p q) (h : Weld s p q) : w.map p = w.map q := by
  cases h with
  | foot i x => ext u : 1; exact (w.join i x u).symm

def sew : C(Surface s × Depth,Space) := ContinuousMap.uncurry
  ⟨Quot.lift w.map w.match_foot,continuous_quot_lift w.match_foot w.map.continuous⟩

theorem on_base (p u) : w.sew (base s p,u) = w.block (p,u) := rfl

theorem on_tail (i p t u) : w.sew (collar s i p t,u) = w.tail i ((p,t),u) := rfl

private lemma glue (x i p t u v) (h : w.block (x,u) = w.tail i ((p,t),v)) :
    (base s x,u) = (collar s i p t,v) := by
  obtain rfl := w.stop i p t v ⟨_,h⟩
  rw [w.join] at h
  rw [zero]
  exact congrArg (Prod.map (base s) id) (w.core h)

theorem injective : Injective w.sew := by
  rintro ⟨x,u⟩ ⟨y,v⟩
  induction x using Quot.inductionOn with | _ x =>
  induction y using Quot.inductionOn with | _ y =>
  rcases x with x|⟨i,p,t⟩ <;> rcases y with y|⟨j,q,r⟩ <;> intro h
  · exact congrArg (Prod.map (base s) id) (w.core (a₁ := (x,u)) (a₂ := (y,v)) h)
  · exact w.glue x j q r u v h
  · exact (w.glue y i p t v u h.symm).symm
  have e : w.tail i ((p,t),u) = w.tail j ((q,r),v) := h
  obtain rfl : i = j := by_contra fun ne => w.separate i j ne _ _ e
  exact congrArg (Prod.map (uncurry (collar s i)) id) (w.straight i e)

theorem embedded [CompactSpace X] [Finite I] [∀ i, CompactSpace (s i)] :
    IsClosedEmbedding w.sew := w.sew.continuous.isClosedEmbedding w.injective

theorem range_sew : range w.sew = range w.block ∪ ⋃ i, range (w.tail i) := by
  ext z
  constructor
  · rintro ⟨⟨x,u⟩,rfl⟩
    induction x using Quot.inductionOn with | _ x =>
    rcases x with p|⟨i,p,t⟩
    · exact .inl ⟨(p,u),rfl⟩
    exact .inr (mem_iUnion.mpr ⟨i,((p,t),u),rfl⟩)
  rintro (⟨⟨x,u⟩,rfl⟩|h)
  · exact ⟨(base s x,u),rfl⟩
  obtain ⟨i,⟨⟨p,t⟩,u⟩,rfl⟩ := mem_iUnion.mp h
  exact ⟨(collar s i p t,u),rfl⟩

theorem trace (K : Set X) : (fun p => w.sew (p,center)) '' extend s K =
    (fun p => w.block (p,center)) '' K ∪
      ⋃ i, (fun p => w.tail i (p,center)) '' {p | (p.1:X) ∈ K} := by
  rw [extend,image_union,image_image,image_iUnion]
  simp only [image_image,on_base,on_tail]

end Mount

#print axioms Mount.embedded
#print axioms Mount.range_sew
#print axioms Mount.trace

end Flanges
end Diao
end
