module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card

/-!
A finite triangular mesh. A 1-cochain is stored on ordered pairs; its
value on an unoriented edge is the sum of the two entries. This avoids
orienting the mesh or choosing representatives of unordered pairs. A face
colouring records a 2-chain over 𝔽₂. A wall separates unlike faces.
-/

@[expose] public section

open Set Function
open scoped Classical

noncomputable section
namespace Diao

abbrev Bit := ZMod 2

lemma bit_cases (i : Bit) : i = 0 ∨ i = 1 := by revert i; decide

lemma bit_add {G : Type} [AddCommGroup G] [Module Bit G] {x y : G} : x+y = 0 ↔ x = y := by
  rw [← ZModModule.sub_eq_add,sub_eq_zero]

structure Mesh (V F : Type) where
  graph : SimpleGraph V
  conn : graph.Connected
  a : F → V
  b : F → V
  c : F → V
  ab : ∀ f, graph.Adj (a f) (b f)
  bc : ∀ f, graph.Adj (b f) (c f)
  ca : ∀ f, graph.Adj (c f) (a f)

namespace Mesh

abbrev Form (V : Type) := V × V → Bit
abbrev Chain (V : Type) := Form V →ₗ[Bit] Bit

variable {V F : Type} (M : Mesh V F)

def edge (x y : V) : Chain V := LinearMap.proj (R := Bit) (φ := fun _ => Bit) (x,y) +
  LinearMap.proj (R := Bit) (φ := fun _ => Bit) (y,x)

lemma edge_apply (x y : V) (w : Form V) : edge x y w = w (x,y) + w (y,x) := rfl

lemma flip (x y : V) : edge x y = edge y x := by unfold edge; rw [add_comm]

def spike (x y : V) : Form V := Pi.single (x,y) 1

lemma spike_iff {x y : V} (h : x ≠ y) (u v : V) :
    edge x y (spike u v) = if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0 := by
  simp only [edge_apply,spike,Pi.single_apply,Prod.mk.injEq]
  split_ifs <;> first | rfl | grind

def incident (x : V) (f : F) := x = M.a f ∨ x = M.b f ∨ x = M.c f

def along (x y : V) (f : F) := M.incident x f ∧ M.incident y f

def circuit (f : F) : Chain V := edge (M.a f) (M.b f) + edge (M.b f) (M.c f) + edge (M.c f) (M.a f)

def curl : Form V →ₗ[Bit] (F → Bit) := LinearMap.pi M.circuit

lemma curl_val (w : Form V) (f : F) : M.curl w f =
    edge (M.a f) (M.b f) w + edge (M.b f) (M.c f) w + edge (M.c f) (M.a f) w := rfl

def Exact : Prop := ∀ w, M.curl w = 0 → ∃ g : V → Bit,
  ∀ x y, M.graph.Adj x y → edge x y w = g x + g y

/-- Each edge bounds two triangles. Around each vertex, faces are
connected by steps across incident edges. -/
structure Closed : Prop where
  cover : ∀ x, ∃ f, M.incident x f
  two : ∀ {x y}, M.graph.Adj x y → ∃ f g, f ≠ g ∧ ∀ i, M.along x y i ↔ i = f ∨ i = g
  star : ∀ x (t : F → Bit),
    (∀ y, M.graph.Adj x y → ∀ f g, M.along x y f → M.along x y g → t f = t g) →
      ∀ f g, M.incident x f → M.incident x g → t f = t g

lemma neighbors {x y : V} (ne : x ≠ y) {f : F} (inc : M.along x y f) : M.graph.Adj x y := by
  rcases inc with ⟨(rfl|rfl|rfl),(rfl|rfl|rfl)⟩ <;>
    first | contradiction | exact M.ab f | exact M.bc f | exact M.ca f |
      exact (M.ab f).symm | exact (M.bc f).symm | exact (M.ca f).symm

theorem curl_spike (x y : V) (f : F) :
    M.curl (spike x y) f = if x ≠ y ∧ M.along x y f then 1 else 0 := by
  have ab := (M.ab f).ne
  have bc := (M.bc f).ne
  have ca := (M.ca f).ne
  rw [curl_val,spike_iff ab,spike_iff bc,spike_iff ca]
  by_cases h : x ≠ y ∧ M.along x y f
  · rw [ite_eq_left h]
    rcases h with ⟨ne,(rfl|rfl|rfl),(rfl|rfl|rfl)⟩ <;>
      first | contradiction | simp [ab,bc,ca,ab.symm,bc.symm,ca.symm]
  rw [ite_eq_right h]
  unfold along incident at h
  split_ifs <;> first | rfl | grind

theorem Closed.other {M : Mesh V F} (h : M.Closed) (x : V) (f : F) :
    ∃ g, M.incident x g ∧ g ≠ f := by
  obtain ⟨i,hi⟩ := h.cover x
  have adj : ∃ y, M.graph.Adj x y := by
    rcases hi with rfl|rfl|rfl
    · exact ⟨_,M.ab i⟩
    · exact ⟨_,M.bc i⟩
    exact ⟨_,M.ca i⟩
  obtain ⟨_,ha⟩ := adj
  obtain ⟨j,k,ne,hit⟩ := h.two ha
  by_cases e : k = f
  · exact ⟨j,((hit j).mpr (.inl rfl)).1,ne.trans_eq e⟩
  exact ⟨k,((hit k).mpr (.inr rfl)).1,e⟩

variable [Fintype F]

def rim (t : F → Bit) : Chain V := ∑ f, t f • M.circuit f

lemma rim_val (t : F → Bit) (w : Form V) : M.rim t w = ∑ f, t f * M.curl w f := by
  rw [rim,LinearMap.sum_apply]; rfl

lemma rim_add (t u : F → Bit) : M.rim (t+u) = M.rim t + M.rim u := by
  simp only [rim,Pi.add_apply,add_smul,Finset.sum_add_distrib]

lemma rim_single (f : F) : M.rim (Pi.single f 1) = M.circuit f := by
  rw [rim,Finset.sum_eq_single f]
  · simp
  · intro g _ ne; simp [ne]
  simp

lemma across {x y : V} (ne : x ≠ y) {f g : F} (diff : f ≠ g)
    (hit : ∀ i, M.along x y i ↔ i = f ∨ i = g) (t : F → Bit) :
    M.rim t (spike x y) = t f + t g := by
  rw [rim_val]
  have h (i : F) : t i * M.curl (spike x y) i =
      (if i = f then t f else 0) + (if i = g then t g else 0) := by
    rw [curl_spike,hit]
    by_cases a : i = f
    · simp [a,diff,ne]
    by_cases b : i = g
    · simp [b,diff.symm,ne]
    simp [a,b]
  simp [h,Finset.sum_add_distrib]

end Mesh
end Diao
end
