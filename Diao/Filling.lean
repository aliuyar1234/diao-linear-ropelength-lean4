module

public import Diao.Mesh
import Mathlib.Algebra.Field.ZMod

/-!
A closed walk functional vanishing on cocycles has a face filling. Two
fillings differ by the whole sphere or by zero. The same test at a single
vertex identifies the strict sides without choosing an outside face.
-/

@[expose] public section

open Set Function
open scoped Classical

noncomputable section
namespace Diao.Mesh

variable {V F : Type} {M : Mesh V F}

lemma units {I : Type} [Fintype I] [DecidableEq I] (z : I → Bit) :
    ∑ i, z i • (Pi.single i (1:Bit) : I → Bit) = z := by
  ext i
  simp [Finset.sum_apply,Pi.single_apply]

lemma expansion [Fintype V] (l : Chain V) (w : Form V) :
    l w = ∑ z : V × V, w z * l (spike z.1 z.2) := by
  conv_lhs => rw [← units w,map_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [map_smul,smul_eq_mul]; rfl

lemma same [Fintype V] {l m : Chain V} (e : ∀ x y, l (spike x y) = m (spike x y)) : l = m := by
  apply LinearMap.ext
  intro w
  rw [expansion l,expansion m]; simp only [e]

variable [Fintype F]

theorem filling {l : Chain V} (h : ∀ w, M.curl w = 0 → l w = 0) :
    ∃ t : F → Bit, M.rim t = l := by
  have sub : l ∈ LinearMap.range M.curl.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    exact h
  obtain ⟨g,rfl⟩ := sub
  refine ⟨fun f => g (Pi.single f 1),?_⟩
  ext w
  rw [rim_val,LinearMap.dualMap_apply]
  conv_rhs => rw [← units (M.curl w),map_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [map_smul,smul_eq_mul,mul_comm]

theorem no_edge {x y : V} (ne : ¬M.graph.Adj x y) (t : F → Bit) :
    M.rim t (spike x y) = 0 := by
  rw [rim_val]
  exact Finset.sum_eq_zero fun f _ => by
    rw [curl_spike,ite_eq_right (fun h => ne (M.neighbors h.1 h.2)),mul_zero]

theorem Closed.around {t : F → Bit} {x : V} (h : M.Closed)
    (e : ∀ y, M.graph.Adj x y → M.rim t (spike x y) = 0) :
    ∀ f g, M.incident x f → M.incident x g → t f = t g := by
  apply h.star
  intro y ha f g hf hg
  obtain ⟨i,j,diff,hit⟩ := h.two ha
  have eq := bit_add.mp ((M.across ha.ne diff hit t).symm.trans (e y ha))
  rcases (hit f).mp hf with a|a <;> rcases (hit g).mp hg with b|b <;> simp [a,b,eq]

lemma on_walk {G : SimpleGraph V} {X : Type} (f : V → X)
    (step : ∀ x y, G.Adj x y → f x = f y) {x y : V} (h : G.Reachable x y) : f x = f y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons a _ ih => exact (step _ _ a).trans ih

theorem Closed.uniform {t : F → Bit} (h : M.Closed) (e : M.rim t = 0) (f g : F) :
    t f = t g := by
  choose k hk using h.cover
  have around (x i) (inc : M.incident x i) : t i = t (k x) :=
    h.around (fun _ _ => by rw [e]; rfl) _ _ inc (hk x)
  have step (x y) (ha : M.graph.Adj x y) : t (k x) = t (k y) := by
    obtain ⟨i,_,_,hi⟩ := h.two ha
    have a := (hi i).mpr (.inl rfl)
    exact (around x i a.1).symm.trans (around y i a.2)
  exact (around (M.a f) _ (.inl rfl)).trans ((on_walk (t ∘ k) step (M.conn _ _)).trans
    (around (M.a g) _ (.inl rfl)).symm)

theorem Closed.constant [Fintype V] (h : M.Closed) (b : Bit) : M.rim (fun _ => b) = 0 := by
  apply same
  intro x y
  by_cases a : M.graph.Adj x y
  · obtain ⟨_,_,diff,hit⟩ := h.two a
    rw [M.across a.ne diff hit,ZModModule.add_self]; rfl
  exact no_edge a _

theorem Closed.complement [Fintype V] (h : M.Closed) (t : F → Bit) :
    M.rim (fun i => t i + 1) = M.rim t := by
  change M.rim (t + fun _ => 1) = _
  rw [rim_add,h.constant,add_zero]

#print axioms filling
#print axioms Closed.uniform
#print axioms Closed.complement

end Diao.Mesh
end
