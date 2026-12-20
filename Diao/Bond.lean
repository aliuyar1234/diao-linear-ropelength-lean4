module

public import Diao.Filling
import Mathlib.Tactic.Abel

/-!
An edge closed by the two paths to the root gives a fundamental cycle.
Rather than having to order its vertices, we use the dual description:
the set of crossed edges is a nonempty inclusion-minimal cut of faces.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao.Mesh

variable {V F : Type} {M : Mesh V F} {P : V → Chain V} {x y : V}

def loop (P : V → Chain V) (x y : V) := (P x + P y) + edge x y

lemma loop_val (P : V → Chain V) (x y : V) (w : Form V) :
    loop P x y w = (P x w + P y w) + edge x y w := rfl

lemma reverse (P : V → Chain V) (x y) : loop P x y = loop P y x := by
  rw [loop,loop,add_comm (P x),flip]

lemma triangle (M : Mesh V F) (P : V → Chain V) (i : F) :
    loop P (M.a i) (M.b i) + loop P (M.b i) (M.c i) + loop P (M.c i) (M.a i) = M.circuit i := by
  unfold loop
  rw [show ∀ a b c d e f : Chain V, a+b+(c+d)+(e+f) = (a+c+e)+(b+d+f) from
    fun _ _ _ _ _ _ => by abel,ZModModule.add_add_add_cancel,
    add_comm (P (M.c i)) (P (M.a i)),ZModModule.add_self,zero_add]; rfl

def Paths (M : Mesh V F) (P : V → Chain V) :=
  (∀ x y, M.graph.Adj x y → ∀ w, M.curl w = 0 → loop P x y w = 0) ∧
  (∀ x y, M.graph.Adj x y → loop P x y ≠ 0 → ∀ z, P z (spike x y) = 0)

lemma Paths.off (h : M.Paths P) (ha : M.graph.Adj x y) (ne : loop P x y ≠ 0) (u v) :
    loop P u v (spike x y) = edge u v (spike x y) := by
  rw [loop_val,h.2 _ _ ha ne,h.2 _ _ ha ne,add_zero,zero_add]

variable [Fintype F]

def Bond (M : Mesh V F) (t : F → Bit) : Prop :=
  M.rim t ≠ 0 ∧ ∀ u : F → Bit,
    (∀ x y, M.graph.Adj x y → M.rim t (spike x y) = 0 → M.rim u (spike x y) = 0) →
    M.rim u = 0 ∨ M.rim u = M.rim t

lemma rim_flip (M : Mesh V F) (t : F → Bit) (x y : V) :
    M.rim t (spike y x) = M.rim t (spike x y) := by
  rw [rim_val,rim_val]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [curl_spike,curl_spike]
  unfold along
  split_ifs <;> first | rfl | grind

variable [LinearOrder V]

def erase (P : V → Chain V) (w : Form V) : Form V := fun z => if z.1 < z.2 then loop P z.1 z.2 w else 0

lemma erased {x y : V} (ne : x ≠ y) (P : V → Chain V) (w : Form V) :
    edge x y (erase P w) = loop P x y w := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · simp [edge_apply,erase,lt,lt.not_gt]
  simp [edge_apply,erase,lt,lt.not_gt,reverse P y x]

lemma erase_rim (M : Mesh V F) (t : F → Bit) (P : V → Chain V) (w : Form V) :
    M.rim t (erase P w) = M.rim t w := by
  have same : M.curl (erase P w) = M.curl w := by
    funext f
    rw [curl_val,erased (M.ab f).ne,erased (M.bc f).ne,erased (M.ca f).ne]
    exact DFunLike.congr_fun (triangle M P f) w
  rw [rim_val,rim_val,same]

variable [Fintype V]

lemma no_loops (t : F → Bit) (P : V → Chain V)
    (outside : ∀ x y, M.graph.Adj x y → loop P x y ≠ 0 → M.rim t (spike x y) = 0) :
    M.rim t = 0 := by
  apply LinearMap.ext
  intro w
  rw [← erase_rim M t P w,expansion]
  refine Finset.sum_eq_zero (fun ⟨x,y⟩ _ => ?_)
  by_cases ha : M.graph.Adj x y
  · by_cases ne : loop P x y = 0
    · simp [erase,ne]
    rw [outside x y ha ne,mul_zero]
  rw [no_edge ha,mul_zero]

theorem Paths.bond (h : M.Paths P) (adj : M.graph.Adj x y) {t : F → Bit}
    (e : M.rim t = loop P x y) (ne : M.rim t ≠ 0) : M.Bond t := by
  have chord : loop P x y ≠ 0 := e ▸ ne
  have wall : M.rim t (spike x y) = 1 := by
    rw [e,h.off adj chord,spike_iff adj.ne,ite_eq_left (.inl ⟨rfl,rfl⟩)]
  refine ⟨ne,?_⟩
  intro u sub
  have outside (a b) (ha : M.graph.Adj a b) (n : loop P a b ≠ 0)
      (s : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) : M.rim t (spike a b) = 0 := by
    rw [e,h.off ha n,spike_iff adj.ne,ite_eq_right s]
  rcases bit_cases (M.rim u (spike x y)) with k|k
  · left
    apply no_loops u P
    intro a b ha n
    by_cases eq : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    · rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact k
      rwa [rim_flip]
    exact sub a b ha (outside a b ha n eq)
  right
  rw [← bit_add,← rim_add]
  apply no_loops _ P
  intro a b ha n
  rw [rim_add,LinearMap.add_apply,bit_add]
  by_cases eq : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact k.trans wall.symm
    rw [rim_flip,rim_flip M t]; exact k.trans wall.symm
  have zero := outside a b ha n eq
  exact (sub a b ha zero).trans zero.symm

#print axioms Paths.bond

end Diao.Mesh
end
