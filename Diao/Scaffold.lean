module

public import Diao.Weighted
public import Diao.Nerve
public import Diao.Surgery
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
Separate the combinatorics of a cut from its local realization. Put the
crossings and old ends in face interiors. Each has a designated corner
of its face. Windows are vertices, not faces: a wall through such a vertex
must split it, no matter how many old ends it carries.
-/

@[expose] public section

open Set Real Function

noncomputable section
namespace Diao

variable {V F : Type} {s : Counts} {M : Mesh V F}

theorem Mesh.Stars.spherical (h : M.Stars Surgery.Sphere) : M.Exact := by
  let _ : SimplyConnectedSpace Surgery.Sphere :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  let _ : LocallyPathConnectedSpace Surgery.Sphere :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact h.exact

structure Scaffold (s : Counts) (M : Mesh V F) extends Pins s V where
  site : Fin s.crossings → F
  endAt : Fin s.ends → F
  cross_corner : ∀ i, M.incident (crossing i) (site i)
  end_corner : ∀ i, M.incident (first i) (endAt i)

namespace Scaffold

variable (A : Scaffold s M) {t : F → Bit}

def counts (t : F → Bit) (q : ℕ) (b : Bool) : Counts :=
  ⟨{i | t (A.site i) = Mesh.bit b}.ncard,
   {i | t (A.endAt i) = Mesh.bit b}.ncard + q,
   (A.window ⁻¹' M.inside t (Mesh.bit b)).ncard + 1⟩

private lemma charge [Finite V] (b : Bool) {n}
    (f : Fin n ↪ V) (g : Fin n → F) (pair : ∀ i, M.incident (f i) (g i)) :
    {i | t (g i) = Mesh.bit b}.ncard ≤
      (f ⁻¹' M.inside t (Mesh.bit b)).ncard + (M.belt t).ncard := by
  have sub : {i | t (g i) = Mesh.bit b} ⊆
      f ⁻¹' M.inside t (Mesh.bit b) ∪ f ⁻¹' M.belt t := by
    intro i hi
    by_cases wall : f i ∈ M.belt t
    · exact Or.inr wall
    rw [Mesh.belt,notMem_compl_iff] at wall
    left
    intro j e
    rcases wall with l|r
    · exact (l _ e).trans ((l _ (pair i)).symm.trans hi)
    exact (r _ e).trans ((r _ (pair i)).symm.trans hi)
  exact (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans (Nat.add_le_add_left
    (ncard_le_ncard_of_injOn f (fun _ hi => hi) f.injective.injOn) _))

variable [Fintype V] [Fintype F]

theorem side (h : M.Closed) (c : M.Contour t) {q : ℕ} (slot : q ≤ 4*c.walk.length)
    (short : ((A.toPins.census M t).wall.ncard:ℝ) ≤ √(8*(64*s.order:ℝ)))
    {m : ℝ} (hm : 1 ≤ m) (hs : s.weight ≤ m) (b : Bool) :
    Side s (A.counts t q b) m ((A.toPins.census M t).load b) := by
  have wall := CycleCut.wall_bound _ short hm hs
  rw [show (A.toPins.census M t).wall = M.belt t from M.on_belt t] at wall
  rw [A.toPins.load M h]
  refine ⟨_,_,_,?_,?_,rfl,?_,?_,le_rfl⟩
  · simpa only [Nat.card_fin] using (A.first ⁻¹' M.inside t (Mesh.bit b)).ncard_le_card
  · simpa only [Nat.card_fin] using (A.window ⁻¹' M.inside t (Mesh.bit b)).ncard_le_card
  · have cross := Nat.cast_le (α := ℝ) |>.mpr (charge (t := t) b _ _ A.cross_corner)
    rw [Nat.cast_add] at cross
    exact cross.trans (add_le_add_right wall _)
  have ends := Nat.cast_le (α := ℝ) |>.mpr (charge (t := t) b _ _ A.end_corner)
  rw [c.length h] at slot
  have hits := Nat.cast_le (α := ℝ) |>.mpr slot
  dsimp only [counts]
  push_cast at ends hits ⊢
  linarith only [ends,hits,wall,Nat.cast_nonneg (α := ℝ) (M.belt t).ncard]

end Scaffold

variable {P : Type} {size : P → Counts} {cut : P → P → P → Prop}

/-- Realizing an arbitrary simple wall is local. There is no requirement
that a specified wall be short or balanced. -/
def HasScaffolds (size : P → Counts) (cut : P → P → P → Prop) : Prop :=
  ∀ p, ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (M : Mesh V F) (A : Scaffold (size p) M),
    M.Closed ∧ Nonempty (M.Stars Surgery.Sphere) ∧ Fintype.card V ≤ 64*(size p).order ∧
    ∀ t, M.Bond t → ∀ c : M.Contour t, ∃ q ≤ 4*c.walk.length, ∃ l r, cut p l r ∧
      size l = A.counts t q false ∧ size r = A.counts t q true

theorem HasScaffolds.separator (h : HasScaffolds size cut) : Separator size cut := by
  intro p m hm hs
  obtain ⟨V,F,fv,ff,M,A,closed,⟨stars⟩,card,realize⟩ := h p
  obtain ⟨t,bond,⟨c⟩,short,bal⟩ := A.toPins.separator M closed stars.spherical card
  obtain ⟨q,slots,l,r,ok,left,right⟩ := realize t bond c
  have charge := A.side closed c slots short hm hs
  exact ⟨l,r,_,_,ok,(A.toPins.census M t).sum_le.trans hs,
    by linarith only [bal false,hs],by linarith only [bal true,hs],
    left.symm ▸ charge false,right.symm ▸ charge true⟩

#print axioms Mesh.Stars.spherical
#print axioms Scaffold.side
#print axioms HasScaffolds.separator

end Diao
end
