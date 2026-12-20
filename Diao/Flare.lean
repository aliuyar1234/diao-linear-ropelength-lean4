module

public import Diao.Domains

/-! Reserve an outward collar along the actual drawing. The ignored
part of the drawing in each window is still entirely unrestricted. -/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao.Material.Caps
open Plot (Phase)
open Surgery (Sphere)
open Paint.Radial (disk w)
open Paint.Radial renaming point → beam

variable {D : Diagram} {g : D.Guard} {p : Material g} (C : Caps p)

lemma border (j) : frontier (disk (C.k j) 1) = p.rim j := by
  rw [disk,Paint.image_edge (C.emb j) (isCompact_closedBall _ _),frontier_closedBall _ one_ne_zero,C.rim]

lemma rim_part (j) : p.rim j ⊆ frontier p.U := by rw [p.border]; exact subset_iUnion _ j

lemma rim_inside (j) : p.rim j ⊆ p.U := (rim_part j).trans p.closed.frontier_subset

lemma closed_disk (j) : disk (C.k j) 1 = C.k j '' ball 0 1 ∪ p.rim j := by
  have d := (Paint.Radial.region (C.emb j) one_pos).closed
  rw [← Paint.Radial.inside (C.emb j) one_pos,← C.border,d.frontier_eq,union_sdiff_cancel interior_subset]

lemma apart : Pairwise (fun i j => Disjoint (disk (C.k i) 1) (disk (C.k j) 1)) := by
  intro i j n
  rw [C.closed_disk,C.closed_disk,disjoint_union_left,disjoint_union_right,disjoint_union_right]
  have a (l m) : Disjoint (C.k l '' ball 0 1) (p.rim m) :=
    disjoint_left.mpr fun _ h k => C.out _ h (rim_inside _ k)
  exact ⟨⟨C.sep n,a i j⟩,(a j i).symm,p.separate n⟩

lemma misses (j) : Disjoint (disk (C.k j) 1) (interior p.U) := by
  rw [C.closed_disk,disjoint_union_left]
  exact ⟨disjoint_left.mpr fun _ h k => C.out _ h (interior_subset k),
    disjoint_left.mpr fun _ h => (rim_part _ h).2⟩

def dots (j) := {z | beam (C.k j) 1 z ∈ D.upper '' D.knot}

lemma round (j) (z) : beam (C.k j) 1 z ∈ p.rim j :=
  (C.border j).subset ((Paint.Radial.border (C.emb j) one_pos).symm.subset (mem_range_self _))

lemma dots_finite (j) : (C.dots j).Finite := by
  refine (finite_range p.mark).of_injOn (f := beam (C.k j) 1)
    (fun z m => p.mark_iff.mpr ⟨rim_part _ (C.round _ _),m⟩) ?_
  exact fun _ _ _ _ e => (Paint.Radial.eq (C.emb _) one_pos one_pos e).2

def way (i) := (Paint.Radial.onto (C.target i).2).choose
lemma way_eq (i) : w (C.way i) = C.aim i := (Paint.Radial.onto (C.target i).2).choose_spec

lemma marked (i) : beam (C.k (post p i)) 1 (C.way i) = p.mark i := by
  rw [Paint.Radial.point,C.way_eq,one_smul,(C.target i).1]

lemma dots_iff {j z} : z ∈ C.dots j ↔ ∃ i, post p i = j ∧ C.way i = z := by
  constructor
  · intro h
    obtain ⟨i,e⟩ := p.mark_iff.mpr ⟨rim_part j (C.round _ z),h⟩
    obtain rfl : post p i = j := by_contra fun n => disjoint_left.mp (p.separate n) (mark_at i)
      (e.symm ▸ C.round j z)
    exact ⟨i,rfl,(Paint.Radial.eq (C.emb _) one_pos one_pos ((C.marked i).trans e)).2⟩
  rintro ⟨i,rfl,rfl⟩
  rw [dots,mem_ofPred_eq,C.marked]; exact (p.mark_iff.mp (mem_range_self i)).2

lemma along (i) (s : unitInterval) : C.ray i s = beam (C.k (post p i)) s (C.way i) := by
  rw [ray,Paint.Radial.point,C.way_eq]

def Collared := ∀ j, ∃ r > (1:ℝ), ∀ t ∈ Icc 1 r, ∀ z,
  beam (C.k j) t z ∈ D.upper '' D.knot ↔ z ∈ C.dots j

structure Flare (C : Caps p) (r : ℝ) : Prop where
  lt : 1 < r
  sep : Pairwise (fun i j => Disjoint (disk (C.k i) r) (disk (C.k j) r))
  radial : ∀ j t, t ∈ Icc 1 r → ∀ z, beam (C.k j) t z ∈ D.upper '' D.knot ↔ z ∈ C.dots j

theorem flare (collar : C.Collared) {K : Set Sphere} (cl : IsClosed K) (sub : K ⊆ interior p.U) :
    ∃ r, C.Flare r ∧ ∀ j, disk (C.k j) r ⊆ Kᶜ := by
  have sep : ∀ᶠ r in 𝓝 (1:ℝ), ∀ i j, i ≠ j → Disjoint (disk (C.k i) r) (disk (C.k j) r) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ n => (n h).elim)
    exact (Paint.Radial.enlarge_pair (C.emb i).continuous (C.emb j).continuous (C.apart h)).mono fun _ w _ => w
  have avoids : ∀ᶠ r in 𝓝 (1:ℝ), ∀ j, disk (C.k j) r ⊆ Kᶜ := eventually_all.mpr fun j =>
    widen (C.emb j).continuous one_pos cl.isOpen_compl (subset_compl_iff_disjoint_right.mpr
      ((C.misses j).mono_right sub))
  choose a pos fit using collar
  have hi : ∀ᶠ r in 𝓝 (1:ℝ), ∀ j, r < a j := eventually_all.mpr fun i => eventually_lt_nhds (pos i)
  obtain ⟨r,l,s,m,k⟩ := (eventually_mem_nhdsWithin (s := Ioi (1:ℝ)) |>.and
    (eventually_nhdsWithin_of_eventually_nhds (sep.and (hi.and avoids)))).exists
  exact ⟨r,⟨l,fun {i j} => s i j,fun j t u => fit j t ⟨u.1,u.2.trans (m j).le⟩⟩,k⟩

#print axioms dots_iff
#print axioms flare

end Diao.Material.Caps
end
