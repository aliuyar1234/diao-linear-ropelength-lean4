module

public import Diao.Scaffold

/-!
The boundary of a single face is one of the allowed contours, with
the face on the negative side. Thus one can use the same surface
operation for the two different inductions. Edge charges are local.
-/

@[expose] public section

open Set Function SimpleGraph
open scoped Classical

noncomputable section
namespace Diao.Mesh

variable {V F : Type} {M : Mesh V F} {t : F → Bit}

def lone (f : F) : F → Bit := (fun _ => 1) + Pi.single f 1

theorem on_face (i f : F) : lone f i = bit false ↔ i = f := by
  by_cases eq : i = f <;> simp [eq,lone,bit,ZModModule.add_self]

theorem off_face (i f : F) : lone f i = bit true ↔ i ≠ f := by
  by_cases eq : i = f <;> simp [eq,lone,bit,ZModModule.add_self]

theorem Closed.none_inside (cl : M.Closed) (f : F) : M.inside (lone f) (bit false) = ∅ := by
  refine eq_empty_of_forall_notMem fun x h => ?_
  obtain ⟨i,hi,ne⟩ := cl.other x f
  exact ne ((on_face i f).mp (h i hi))

theorem lone_outside (M : Mesh V F) (f : F) :
    M.inside (lone f) (bit true) = {x | M.incident x f}ᶜ := by
  ext x
  simp [inside,off_face]; grind

variable [Fintype F]

def Contour.cost (c : M.Contour t) (load : Sym2 V → ℕ) := (c.walk.edges.map load).sum

theorem Contour.bound (c : M.Contour t) {load : Sym2 V → ℕ} (unit : ∀ e, load e ≤ 4) :
    c.cost load ≤ 4*c.walk.length := by
  suffices ∀ l : List (Sym2 V), (l.map load).sum ≤ 4*l.length by
    simpa [cost] using this c.walk.edges
  intro l
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; have := unit i; omega

def faceCost (M : Mesh V F) (load : Sym2 V → ℕ) (f : F) :=
  load s(M.a f,M.b f) + load s(M.b f,M.c f) + load s(M.c f,M.a f)

theorem Closed.face_cut [Fintype V] (cl : M.Closed) (f : F) (load : Sym2 V → ℕ) :
    ∃ c : M.Contour (lone f), c.cost load = M.faceCost load f := by
  let p := Walk.cons (M.ab f) (.cons (M.bc f) (.cons (M.ca f) .nil))
  have cycle : p.IsCycle := by
    simp [p,Walk.cons_isCycle_iff,Walk.cons_isPath_iff,(M.ab f).ne,(M.ab f).ne.symm,
      (M.bc f).ne,(M.ca f).ne,(M.ca f).ne.symm]
  have edge : M.rim (lone f) = steps p := by
    rw [lone,rim_add,cl.constant,rim_single,zero_add]
    simp only [p,circuit,steps,zero_add]; abel
  refine ⟨⟨_,p,cycle,fun x y => by rw [edge,steps_test cycle]⟩,?_⟩
  simp [Contour.cost,faceCost,p,add_assoc]

#print axioms Closed.face_cut
#print axioms Contour.bound

end Diao.Mesh
end
