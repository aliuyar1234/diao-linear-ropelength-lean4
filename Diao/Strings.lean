module

public import Diao.Dye

/-! Indexed families of curves, converted to simple graphs only after subdivision. -/

@[expose] public section

open Set Function Topology
open scoped Classical

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)

structure Strings (I : Type) where
  X : Set Sphere
  fin : X.Finite
  a : I → Sphere
  b : I → Sphere
  L : I → Set Sphere
  arcs : ∀ i, Edge (a i) (b i) (L i)
  start : ∀ i, a i ∈ X
  stop : ∀ i, b i ∈ X
  pins : ∀ i, ∀ z ∈ X, z ∈ L i → z = a i ∨ z = b i
  apart : ∀ i j, ∀ z ∈ L i, z ∈ L j → z ∉ X → i = j
  pairs : Injective fun i => s(a i,b i)

namespace Strings
variable {I : Type} (S : Strings I)

lemma ne (i : I) : S.a i ≠ S.b i := by
  obtain ⟨p,_,h,_⟩ := S.arcs i
  exact fun e => zero_ne_one (h (p.source.trans (e.trans p.target.symm)))

def join (i : I) := s(S.a i,S.b i)

def path (e : Sym2 Sphere) := {z | ∃ i, e = S.join i ∧ z ∈ S.L i}

theorem path_at (i : I) : S.path (S.join i) = S.L i := by
  ext z
  refine ⟨?_,fun m => ⟨i,rfl,m⟩⟩
  rintro ⟨j,h,k⟩
  rwa [S.pairs h]

def net : Net S.X where
  g := {
    Adj x y := s(x.val,y.val) ∈ range S.join
    symm := ⟨fun _ _ h => Sym2.eq_swap ▸ h⟩
    loopless := ⟨by
      rintro x ⟨i,h⟩
      rcases Sym2.eq_iff.mp h with ⟨e,f⟩|⟨e,f⟩ <;> exact S.ne i (e.trans f.symm)⟩ }
  p := Subtype.val
  inj := Subtype.val_injective
  line e := S.path (e.map Subtype.val)
  arc := by
    rintro x y ⟨i,h⟩
    rw [Sym2.map_mk,← h,S.path_at]
    rcases Sym2.eq_iff.mp h with ⟨e,f⟩|⟨e,f⟩
    · rw [← e,← f]; exact S.arcs i
    rw [← e,← f]; exact (S.arcs i).rev
  pins := by
    rintro x y z ⟨i,h⟩ k
    rw [Sym2.map_mk,← h,S.path_at] at k
    have pin := S.pins i _ z.property k
    rw [← Subtype.val_inj,← Subtype.val_inj (b := y)]
    rcases Sym2.eq_iff.mp h with ⟨e,f⟩|⟨e,f⟩ <;> grind
  unique := by
    rintro e f z _ _ out ⟨i,h,m⟩ ⟨j,g,k⟩
    obtain rfl := S.apart i j _ m k (fun a => out ⟨⟨_,a⟩,rfl⟩)
    exact Sym2.map.injective Subtype.val_injective (h.trans g.symm)

theorem has (i : I) {x y : S.X} (a : x.val = S.a i) (b : y.val = S.b i) :
    S.net.g.Adj x y ∧ S.net.line s(x,y) = S.L i := by
  change s(x.val,y.val) ∈ range S.join ∧ S.path s(x.val,y.val) = S.L i
  rw [a,b]; exact ⟨mem_range_self i,S.path_at i⟩

theorem line {e} (m : e ∈ S.net.g.edgeSet) : ∃ i, S.net.line e = S.L i := by
  induction e using Sym2.inductionOn with
  | mk x y =>
    obtain ⟨i,h⟩ := S.net.g.mem_edgeSet.mp m
    exact ⟨i,(congrArg S.path h.symm).trans (S.path_at i)⟩

def add (A : Set Sphere) (fin : A.Finite) (off : A ⊆ S.net.inkᶜ) : Strings I where
  X := S.X ∪ A
  fin := S.fin.union fin
  a := S.a
  b := S.b
  L := S.L
  arcs := S.arcs
  start i := .inl (S.start i)
  stop i := .inl (S.stop i)
  pins := by
    rintro i z (m|m) h
    · exact S.pins i _ m h
    obtain ⟨u,v⟩ := S.has i (x := ⟨_,S.start i⟩) (y := ⟨_,S.stop i⟩) rfl rfl
    exact (off m (S.net.sub u (v.symm.subset h))).elim
  apart i j z u v w := S.apart i j z u v (fun m => w (.inl m))
  pairs := S.pairs

theorem pads (p : Sphere) : ∃ A ⊆ S.net.inkᶜ, A.Finite ∧ A.ncard = 3 := by
  let _ := S.fin.to_subtype
  suffices S.net.inkᶜ.Infinite from this.exists_subset_ncard_eq 3
  intro fin
  have eq := S.net.dense.closure_eq
  rw [fin.isClosed.closure_eq] at eq
  obtain ⟨f,emb,_⟩ := Paint.sky p
  have inf : Infinite Sphere := Infinite.of_injective f emb.injective
  exact Set.infinite_univ (eq ▸ fin)

#print axioms net
#print axioms pads

end Strings
end Diao.Plot
end
