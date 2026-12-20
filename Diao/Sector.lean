module

public import Diao.Sprig

/-!
Descend the terminal model to the actual closed disk in the projection
sphere. No angle coordinate is chosen at the common centre. The resulting
tile in physical space reads a closed, possibly unbounded, part of ℝ³.
-/

@[expose] public section

open Function Topology Metric
open Set hiding center

noncomputable section
namespace Diao.Bowl

open Rack Stamp
open Surgery (Sphere)

variable {n : ℕ} {D : Diagram} {v : Space → ℝ} {U : Set Sphere} {r : Tape}

def pinPath (e : Sector n → Sphere) (σ : Fin n → Option Bool) (i : Fin n) (t : Radius) :=
  (e (label i,t),taper (σ i) t)

/-- The blank patch fixes Euclidean coordinates on a small open piece
of one straight side of the collar. It need not meet any marked point. -/
def PatchAt (D : Diagram) (e : Sector n → Sphere) :=
  ∃ p : Space, ∃ r > (0:ℝ), ∃ F : Motion, ∀ x ∈ closedBall p r,
    |‖D.d‖ * height D.d x| ≤ 1/2 ∧ F x 2 = width n + ‖D.d‖ * height D.d x ∧
    |F x 1| ∈ Icc (100*dim n:ℝ) (width n/2) ∧
    ∃ j : Label n, ∃ t : Radius, 3 ≤ (t:ℝ) ∧ F x 0 = t.val-4 ∧
      bare (j,center) = (F x 1,width n) ∧ D.upper x = e (j,t)

structure Disk (D : Diagram) (v : Space → ℝ) (U : Set Sphere) (r : Tape) where
  count : ℕ
  small : count ≤ 4
  σ : Fin count → Option Bool
  pair : Pairs σ
  e : Sector count → Sphere
  cont : Continuous e
  full : range e = U
  ident : ∀ x y, e x = e y ↔ x.2 = y.2 ∧ ((x.2:ℝ) = 0 ∨ x.1 = y.1)
  ink : D.onSphere v ∩ U ×ˢ univ = ⋃ i, range (pinPath e σ i)
  tape : ∀ y z, r 0 y z ↔ ∃ j : Label count, y = e (j,rim) ∧ z = ⟨count,j⟩

namespace Disk

variable (a : Disk D v U r)

def cast (x : Block a.count) := (a.e x.1,x.2)

private theorem same (x y : Block a.count) : a.cast x = a.cast y ↔ mold x = mold y := by
  rw [cast,cast,Prod.mk.injEq,a.ident,mold,mold,identify x.1.2.property.1 y.1.2.property.1,
    Subtype.ext_iff (a1 := x.1.2) (a2 := y.1.2)]
  tauto

private theorem descends : ∃ f : range a.cast → Space, IsClosedEmbedding f ∧
    ∀ x, f (rangeFactorization a.cast x) = mold x := by
  let _ : Fact (0 < Belt.period a.count) := ⟨Belt.pos _⟩
  let q : C(Block a.count,range a.cast) := ⟨rangeFactorization a.cast,
    ((a.cont.comp continuous_fst).prodMk continuous_snd).rangeFactorization⟩
  let F : C(Block a.count,Space) := ⟨mold,continuous_mold⟩
  have quotient := q.continuous.isClosedMap.isQuotientMap q.continuous rangeFactorization_surjective
  have fac : FactorsThrough F q := fun {x y} e => (a.same x y).mp (congrArg Subtype.val e)
  let f := quotient.lift F fac
  have value (x) : f (q x) = mold x := DFunLike.congr_fun (quotient.lift_comp F fac) x
  let _ := quotient.surjective.compactSpace q.continuous
  refine ⟨f,f.continuous.isClosedEmbedding ?_,value⟩
  intro x y
  obtain ⟨b,rfl⟩ := quotient.surjective x
  obtain ⟨c,rfl⟩ := quotient.surjective y
  rw [value,value]; exact fun e => Subtype.ext ((a.same _ _).mpr e)

theorem tile : ∃ X : Tile, X.src = D.upper ⁻¹' U ∧
    (∀ x z, D.pin x = a.cast z → X.f x = mold z) ∧
    X.target ⊆ range (mold (n := a.count)) ∧ X.trace (D.resolution v) = paths a.σ := by
  have all : range a.cast = U ×ˢ univ := by
    change range (Prod.map a.e (id : Depth → Depth)) = _
    rw [range_prodMap,a.full,range_id]
  let _ : Fact (0 < Belt.period a.count) := ⟨Belt.pos _⟩
  have h : IsClosedEmbedding (Subtype.val : range a.cast → Sphere × Depth) :=
    (isCompact_range (show Continuous a.cast from
      (a.cont.comp continuous_fst).prodMk continuous_snd)).isClosed.isClosedEmbedding_subtypeVal
  have univ : range (Subtype.val : range a.cast → Sphere × Depth) = U ×ˢ univ := by
    rw [Subtype.range_val,all]
  let K := (Subtype.val : range a.cast → Sphere × Depth) ⁻¹' D.onSphere v
  let s : Source (D.resolution v) K := (D.page v).restrict h rfl
  have src : s.src = D.upper ⁻¹' U := D.page_part v univ
  obtain ⟨f,hf,value⟩ := a.descends
  refine ⟨s.tile hf,src,?_,(s.target hf).trans ?_,?_⟩
  · intro x z e
    have mem : x ∈ s.src := src.symm.subset (show D.upper x ∈ U from a.full.subset
      ⟨z.1,(congrArg Prod.fst e).symm⟩)
    have read : (s.read ⟨x,mem⟩).val = D.pin x := (D.page v).readback h rfl _
    rw [s.value hf x mem,show s.read ⟨x,mem⟩ = rangeFactorization a.cast z from
      Subtype.ext (read.trans e),value]
  · rintro _ ⟨⟨_,z,rfl⟩,rfl⟩; exact ⟨z,(value z).symm⟩
  rw [s.trace]
  have rel (i : Fin a.count) (t : Radius) :
      a.cast ((label i,t),taper (a.σ i) t) = pinPath a.e a.σ i t := rfl
  ext y; constructor
  · rintro ⟨x,hx,rfl⟩
    have m : x.val ∈ D.onSphere v ∩ U ×ˢ Set.univ := ⟨hx,all.subset x.property⟩
    obtain ⟨i,t,e⟩ := mem_iUnion.mp (a.ink.subset m)
    exact mem_iUnion.mpr ⟨i,t,(value _).symm.trans (congrArg f
      (Subtype.ext ((rel i t).trans e)))⟩
  intro hy
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hy
  have m := a.ink.symm.subset (mem_iUnion.mpr ⟨i,mem_range_self t⟩)
  exact ⟨rangeFactorization a.cast ((label i,t),taper (a.σ i) t),m.1,value _⟩

theorem rigid (spot : PatchAt D a.e) {X : Tile} (src : X.src = D.upper ⁻¹' U)
    (map : ∀ x z, D.pin x = a.cast z → X.f x = mold z) : X.RigidSpot := by
  obtain ⟨p,b,hb,F,patch⟩ := spot
  refine ⟨p,b,hb,F,?_,?_⟩
  · intro x hx
    obtain ⟨_,_,_,j,t,_,_,_,e⟩ := patch x hx
    exact src.symm.subset (a.full.subset ⟨(j,t),e.symm⟩)
  intro x hx
  obtain ⟨small,z,⟨far,near⟩,j,t,ht,time,bare,eq⟩ := patch x hx
  let u := (D.pin x).2
  have depth : width a.count + u = F x 2 := by unfold u; rw [D.pin_local x small,z]
  rw [map x ((j,t),u) (Prod.ext eq rfl),mold,draw,axis_front (by dsimp; linarith),
    cross_front (by dsimp; linarith)]
  dsimp only
  rw [parallel j near bare,depth,← time]
  simp only [brush,Slot.off far,mul_zero,zero_mul,add_zero]
  ext i; fin_cases i <;> rfl

theorem labelled (x z) : r.thicken D 0 x z ↔
    ∃ y : Label a.count, D.upper x = a.e (y,rim) ∧ z = ⟨a.count,y,(D.pin x).2⟩ := by
  rw [Tape.thicken,a.tape]
  constructor
  · rintro ⟨⟨y,eq,h⟩,k⟩; exact ⟨y,eq,(Tag.eq_iff _ _).mpr ⟨h,k⟩⟩
  rintro ⟨y,eq,rfl⟩; exact ⟨⟨y,eq,rfl⟩,rfl⟩

#print axioms tile
#print axioms rigid

end Disk
end Diao.Bowl
end
