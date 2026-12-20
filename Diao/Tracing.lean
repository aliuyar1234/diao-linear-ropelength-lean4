module

public import Diao.BadgeCut
public import Diao.Picture

/-!
The cut operation is the same for a short separating wall and for the
three edges of the distinguished triangle. In either case it must cut
the material in the original sphere. A single grid size per cut suffices.
There is no change of coordinates on an already named rim.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Material

variable {D : Diagram} {g : D.Guard} {G : Set (Material g)}
  {V F : Type} {M : Mesh V F}

def canvas (root : start g ∈ G) (lift : g.Lift) : Drawing D where
  Piece := G
  root := ⟨_,root⟩
  size p := p.val.size
  initial := initial g
  U p := p.val.U
  whole := rfl
  tape p := p.val.r
  lift := lift.v
  continuous := lift.v.continuous.continuousOn
  over := lift.keeps

structure Opened (p l k : Material g) (q : ℕ) : Prop where
  apart : Disjoint l.U k.U
  cross : p.active ⊆ l.active ∪ k.active
  draw : ∃ (R : ℕ) (s : Score (widths (triple p l k)) R),
    s.through = q ∧ Nonempty (Picture (triple p l k) s)

namespace Opened

variable {p l k : Material g} {q : ℕ} (a : Opened p l k q)

include a in
theorem sums : l.size.crossings + k.size.crossings = p.size.crossings ∧
    l.size.ends + k.size.ends = p.size.ends + 2*q := by
  obtain ⟨_,_,hit,⟨pic⟩⟩ := a.draw
  obtain ⟨e,_⟩ := pic.stencil
  have full : l.active ∪ k.active = p.active := by
    refine subset_antisymm ?_ a.cross
    rintro x (⟨hx,m⟩|⟨hx,m⟩)
    · exact ⟨hx,e.over.subset (.inl (.inl m))⟩
    exact ⟨hx,e.over.subset (.inl (.inr m))⟩
  have dis : Disjoint l.active k.active :=
    (a.apart.preimage D.upper).mono inter_subset_right inter_subset_right
  exact ⟨(ncard_union_eq dis (D.finite_crossings.inter_of_left _)
    (D.finite_crossings.inter_of_left _)).symm.trans (congrArg ncard full),hit ▸ e.conservation⟩

theorem cut (root : start g ∈ G) (lift : g.Lift) {P L K : G}
    (route : Opened P.val L.val K.val q) : (canvas root lift).cut P L K := by
  let f := triple P.val L.val K.val
  have eq : (fun w => (triple P L K w).val) = f := by funext w; rcases w with _|(_|_) <;> rfl
  obtain ⟨_,s,_,⟨pic⟩⟩ := route.draw
  obtain ⟨e,_⟩ := pic.stencil
  refine ⟨route.apart,?_,?_⟩
  · change ∀ w, ((fun w => (triple P L K w).val) w).h ≤ P.val.h+1
    rw [eq]
    rintro (_|b)
    · exact Nat.le_succ _
    exact (s.child_windows b).trans_le (Nat.add_le_add_right (s.passed_le b) 1)
  change ∀ R : ℕ, 0 < R → (∀ w, ((fun w => (triple P L K w).val) w).size.ends ≤ R*R) →
    ∃ s : Score (widths (fun w => (triple P L K w).val)) R, Nonempty
      (s.Flat D lift.v (U ∘ fun w => (triple P L K w).val) (r ∘ fun w => (triple P L K w).val))
  rw [eq]
  intro R hr enough
  have w := e.fits hr enough
  obtain ⟨u⟩ := e.retile w
  exact ⟨w.resize,u.flat lift route.cross⟩

#print axioms sums
#print axioms cut

end Opened

def Tracing (p l k : Material g) (A : Scaffold p.size M) (t : F → Bit) (q : ℕ) : Prop :=
  Disjoint l.U k.U ∧
    ∃ (R : ℕ) (s : Score (widths (triple p l k)) R) (e : Picture (triple p l k) s),
      s.through = q ∧ Transfers p l k A t s e.sheet

namespace Tracing

variable {p l k : Material g} {A : Scaffold p.size M} {t : F → Bit} {q : ℕ}
  (a : Tracing p l k A t q)

include a

theorem read : ∃ (R : ℕ) (s : Score (widths (triple p l k)) R) (e : Stencil (triple p l k) s),
    s.through = q ∧ Transfers p l k A t s e.sheet := by
  obtain ⟨R,s,e,hit,data⟩ := a.2
  obtain ⟨u,match_at⟩ := e.stencil
  refine ⟨R,s,u,hit,data.intact,?_,data.split,data.bypass⟩
  intro b v
  rw [match_at]
  exact data.ends b v

theorem counts (cl : M.Closed) : l.size = A.counts t q false ∧ k.size = A.counts t q true := by
  obtain ⟨_,_,_,hit,ok⟩ := a.read
  exact ⟨ok.counts cl a.1 hit false,ok.counts cl a.1 hit true⟩

theorem opened : Opened p l k q := by
  obtain ⟨_,_,_,_,data⟩ := a.read
  obtain ⟨apart,R,s,pic,hit,_⟩ := a
  exact ⟨apart,data.partition,R,s,hit,⟨pic⟩⟩

#print axioms read
#print axioms counts
#print axioms opened

end Tracing
end Diao.Material
end
