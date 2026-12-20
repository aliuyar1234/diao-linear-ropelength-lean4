module

public import Diao.Crosscut
public import Diao.Partition
public import Diao.Layout

/-!
Closed material on the original projection sphere. Counts are computed,
not supplied. At every end we require the shadow to approach from both
sides; this suffices to prove the incidence count without a smoothness
or polygonality requirement on the rim. The interiors of the guarded
crossing charts cannot be bisected by a rim.
-/

@[expose] public section

open Function Topology Set Metric

noncomputable section
namespace Diao

open Surgery (Sphere)

variable {D : Diagram} {g : D.Guard}

structure Material (g : D.Guard) where
  U : Set Sphere
  closed : IsClosed U
  h : ℕ
  n : Fin h → ℕ
  rim : Fin h → Set Sphere
  separate : Pairwise (fun i j => Disjoint (rim i) (rim j))
  border : frontier U = ⋃ i, rim i
  whole : h = 0 → U = univ
  region : h = 1 → Paint.Region U
  r : Tape
  names : ∀ i, Fringe D (n i) (rim i) r i.val
  clear : Disjoint g.core (frontier U)
  both : ∀ x ∈ frontier U ∩ D.upper '' D.knot,
    x ∈ closure (interior U ∩ D.upper '' D.knot) ∩ closure (Uᶜ ∩ D.upper '' D.knot)

namespace Material

def start (g : D.Guard) : Material g where
  U := univ
  closed := isClosed_univ
  h := 0
  n := Fin.elim0
  rim := Fin.elim0
  separate := fun i => Fin.elim0 i
  border := by simp
  whole _ := rfl
  region := by simp
  r := fun _ _ _ => False
  names i := Fin.elim0 i
  clear := by simp
  both := by simp

variable (p : Material g)

def active := D.crossings ∩ D.upper ⁻¹' p.U
def ends := D.shadow ∩ D.upper ⁻¹' frontier p.U
def size : Counts := ⟨p.active.ncard,∑ i, p.n i,p.h⟩

theorem initial (g : D.Guard) : (start g).size = ⟨D.n,0,0⟩ := by
  simp [size,active,start,Diagram.n]

lemma visible (c : D.crossings) : D.upper c ∈ g.core :=
  mem_iUnion.mpr ⟨c,0,mem_ball_self (by norm_num),(g.disk c).origin⟩

theorem regular : Disjoint D.crossings p.ends := by
  rw [disjoint_left]
  exact fun x hx h => disjoint_left.mp p.clear (visible ⟨x,hx⟩) h.2

theorem labels : p.r.boundary p.h = frontier p.U := by
  rw [p.border]
  ext x
  constructor
  · rintro ⟨k,hk,y,e⟩
    let i : Fin p.h := ⟨k,hk⟩
    obtain ⟨j,rfl,_⟩ := ((p.names i).names x y).mp e
    exact mem_iUnion.mpr ⟨i,(p.names i).full.subset (mem_range_self _)⟩
  intro hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,rfl⟩ := (p.names i).full.symm.subset hi
  exact ⟨i,i.isLt,_,((p.names i).names _ _).mpr ⟨j,rfl,rfl⟩⟩

abbrev Labelled := Σ i, Fin (p.n i)

def point (a : p.Labelled) := (p.names a.1).edge (label a.2)

theorem point_inj : Injective p.point := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  have m : p.point ⟨i,s⟩ ∈ p.rim i := (p.names i).full.subset (mem_range_self _)
  obtain rfl : i = j := by_contra fun ne => disjoint_left.mp (p.separate ne) m
    (e.symm ▸ ((p.names j).full.subset (mem_range_self (label t))))
  exact congrArg (Sigma.mk i) (label_inj ((p.names i).emb.injective e))

theorem point_range : range p.point = frontier p.U ∩ D.upper '' D.knot := by
  rw [p.border]
  ext x
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨mem_iUnion.mpr ⟨i,(p.names i).full.subset (mem_range_self _)⟩,
      ((p.names i).marks _).mpr (mem_range_self _)⟩
  rintro ⟨hx,hit⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,rfl⟩ := (p.names i).full.symm.subset hi
  obtain ⟨k,rfl⟩ := ((p.names i).marks _).mp hit
  exact ⟨⟨i,k⟩,rfl⟩

theorem projection (V : Set Sphere) :
    BijOn D.upper (D.shadow ∩ D.upper ⁻¹' V) (V ∩ D.upper '' D.knot) := by
  refine ⟨?_,D.upper_inj.mono inter_subset_left,?_⟩
  · rintro x ⟨⟨y,hy,rfl⟩,hx⟩; exact ⟨hx,y,hy,(D.upper_foot y).symm⟩
  rintro x ⟨hx,y,hy,rfl⟩
  exact ⟨_,⟨mem_image_of_mem _ hy,show D.upper (foot D.d y) ∈ V by rwa [D.upper_foot]⟩,D.upper_foot y⟩

theorem end_bij : BijOn D.upper p.ends (range p.point) := by
  rw [p.point_range]; exact projection _

theorem ends_finite : p.ends.Finite := (finite_range _).of_injOn p.end_bij.mapsTo p.end_bij.injOn

theorem tally : p.ends.ncard = p.size.ends := by
  rw [p.end_bij.ncard_eq,ncard_range_of_injective p.point_inj,Nat.card_sigma]
  simp [size]

theorem fringe (one : p.h = 1) : Nonempty (Fringe D p.size.ends (frontier p.U) p.r 0) := by
  let i : Fin p.h := ⟨0,by omega⟩
  have unique (j : Fin p.h) : j = i := Fin.ext (by dsimp [i]; omega)
  have eq : p.size.ends = p.n i := by
    change ∑ j, p.n j = p.n i
    exact Fintype.sum_eq_single i (fun j h => (h (unique j)).elim)
  have only : frontier p.U = p.rim i := by
    rw [p.border]; exact subset_antisymm (iUnion_subset fun j => (congrArg p.rim (unique j)).subset)
      (subset_iUnion _ i)
  rw [eq,only]; exact ⟨p.names i⟩

theorem no_core (zero : p.size.crossings = 0) : Disjoint p.U g.core := by
  have empty : p.active = ∅ := (ncard_eq_zero (D.finite_crossings.inter_of_left _)).mp zero
  rw [disjoint_left]
  intro x hx hc
  obtain ⟨c,hc⟩ := mem_iUnion.mp hc
  have no : D.upper c ∉ p.U := fun h => (empty ▸ (show (c:Space) ∈ p.active from ⟨c.property,h⟩) :
    (c:Space) ∈ (∅ : Set Space)).elim
  have sub : (g.disk c).land '' ball 0 3 ⊆ g.core := fun _ h => mem_iUnion.mpr ⟨c,h⟩
  have con := (convex_ball _ _).isPreconnected.image _ (g.disk c).emb.continuous.continuousOn
    (s := ball 0 3)
  exact disjoint_left.mp (Paint.side con p.closed (p.clear.mono_left sub)
    (show D.upper c ∈ _ from ⟨0,mem_ball_self (by norm_num),(g.disk c).origin⟩) no) hc hx

theorem windows_pos (hn : 0 < D.n) (zero : p.size.crossings = 0) : 0 < p.h := by
  by_contra! h
  change p.active.ncard = 0 at zero
  rw [active,p.whole (Nat.eq_zero_of_le_zero h),preimage_univ,inter_univ] at zero
  exact hn.ne' zero

theorem edges (hn : 0 < D.n) : Nonempty (D.Edges p.ends) :=
  Diagram.edges hn p.ends_finite p.regular inter_subset_left

#print axioms tally
#print axioms no_core
#print axioms edges

end Material
end Diao
end
