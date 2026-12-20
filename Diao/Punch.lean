module

public import Diao.Channel

/-! Realize disjoint window channels as one labelled material. At
each mark both germs are genuine parts of the original projection. -/

@[expose] public section

open Set Function Topology Filter Metric

noncomputable section
namespace Diao.Material
open Surgery (Sphere)
open Paint.Radial (disk)

variable {I : Type} {D : Diagram} {g : D.Guard} {U : Set Sphere}
  {n : I → ℕ} {A : I → Set Sphere} {e : ∀ i, Label (n i) → Sphere}

structure Punch (D : Diagram) (U : Set Sphere) (A : I → Set Sphere) (e : ∀ i, Label (n i) → Sphere) where
  c : ∀ i, Channel D (A i) (e i)
  sep : Pairwise fun i j => Disjoint (A i) (A j)
  holes : Uᶜ = ⋃ i, interior (A i)

namespace Punch
variable (a : Punch D U A e)
include a

lemma closed : IsClosed U := isOpen_compl_iff.mp (by rw [a.holes]; exact isOpen_iUnion fun _ => isOpen_interior)

lemma disk_closure (i) : closure (interior (A i)) = A i := by
  obtain ⟨k,b,eq,_⟩ := (a.c i).cap
  refine subset_antisymm (closure_minimal interior_subset (a.c i).room.closed) ?_
  rw [← eq,Paint.Radial.inside b one_pos,disk,← closure_ball (0:ℂ) one_ne_zero]
  exact image_closure_subset_closure_image b.continuous

variable [Finite I]

lemma inside : interior U = (⋃ i, A i)ᶜ := by
  rw [← compl_compl U,interior_compl,a.holes,closure_iUnion_of_finite]
  simp only [a.disk_closure]

lemma border : frontier U = ⋃ i, frontier (A i) := by
  rw [frontier,a.closed.closure_eq,a.inside,sdiff_compl]
  ext z
  constructor
  · rintro ⟨m,k⟩
    obtain ⟨i,h⟩ := mem_iUnion.mp k
    exact mem_iUnion.mpr ⟨i,subset_closure h,fun t => (a.holes.symm.subset (mem_iUnion.mpr ⟨i,t⟩)) m⟩
  intro w
  obtain ⟨i,h⟩ := mem_iUnion.mp w
  have k := (a.c i).room.closed.frontier_subset h
  refine ⟨by_contra fun out => ?_,mem_iUnion.mpr ⟨i,k⟩⟩
  obtain ⟨j,m⟩ := mem_iUnion.mp (a.holes.subset out)
  exact h.2 ((show j = i from by_contra fun ne => disjoint_left.mp (a.sep ne) (interior_subset m) k) ▸ m)

lemma alone (i : I) (h : ∀ j, j = i) : Paint.Region U := by
  have all (f : I → Set Sphere) : (⋃ j, f j) = f i :=
    subset_antisymm (iUnion_subset fun j => (congrArg f (h j)).subset) (subset_iUnion _ _)
  refine ⟨a.closed,?_,?_⟩
  · rw [a.holes,all]
    exact ⟨⟨_,((a.c i).inside ((a.c i).level-1,0)).mpr (sub_lt_self _ one_pos)⟩,(a.c i).room.con⟩
  rw [a.inside,all]; exact (a.c i).room.ext.2

lemma both : ∀ z ∈ frontier U ∩ D.upper '' D.knot,
    z ∈ closure (interior U ∩ D.upper '' D.knot) ∩ closure (Uᶜ ∩ D.upper '' D.knot) := by
  rintro z ⟨k,hit⟩
  obtain ⟨i,m⟩ := mem_iUnion.mp (a.border.subset k)
  let b := a.c i
  have here := b.room.closed.frontier_subset m
  obtain ⟨y,rfl⟩ := b.rim.subset m
  let f (x : ℝ) := b.F (x,y)
  have c : Continuous f := b.emb.continuous.comp (continuous_id.prodMk continuous_const)
  have path : ∀ᶠ x in 𝓝 b.level, f x ∈ D.upper '' D.knot := b.along.mono fun _ t => (t y).mpr hit
  have off : ∀ᶠ x in 𝓝 b.level, ∀ j, j ≠ i → f x ∉ A j := by
    refine eventually_all.mpr fun j => ?_
    by_cases n : j = i
    · exact Eventually.of_forall fun _ s => (s n).elim
    exact (c.continuousAt.eventually ((a.c j).room.closed.isOpen_compl.eventually_mem
      (show f b.level ∉ A j from disjoint_left.mp (a.sep (Ne.symm n)) here))).mono fun _ t _ => t
  constructor
  · refine mem_closure_of_tendsto ((c.tendsto b.level).mono_left (nhdsWithin_le_nhds (s := Ioi b.level))) ?_
    filter_upwards [eventually_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (off.and path)]
      with x (hx : b.level < x) ⟨l,h⟩
    refine ⟨a.inside.symm.subset ?_,h⟩
    intro t
    obtain ⟨j,m⟩ := mem_iUnion.mp t
    obtain rfl : j = i := by_contra fun n => l j n m
    exact hx.not_ge ((b.side _).mp m)
  refine mem_closure_of_tendsto ((c.tendsto b.level).mono_left (nhdsWithin_le_nhds (s := Iio b.level))) ?_
  filter_upwards [eventually_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds path] with x hx h
  exact ⟨a.holes.symm.subset (mem_iUnion.mpr ⟨i,(b.inside _).mpr hx⟩),h⟩

theorem realize (safe : g.Buffered U) {h : ℕ} (m : Fin h ≃ I) :
    ∃ w : Material g, w.Ready ∧ w.U = U ∧ w.h = h ∧
      ∀ i, (∀ j : Fin w.h, j.val = (m.symm i).val → w.rim j = frontier (A i)) ∧
        ∀ z, w.r (m.symm i).val (e i z) ⟨n i,z⟩ := by
  let T : Tape := fun k y t => ∃ i, (m.symm i).val = k ∧ ∃ z, y = e i z ∧ t = ⟨n i,z⟩
  let name (j : Fin h) : Fringe D (n (m j)) (frontier (A (m j))) T j.val :=
    ⟨e _,(a.c _).closed,(a.c _).full,(a.c _).marks,fun _ _ => ⟨by
      rintro ⟨i,h,t,p,q⟩
      obtain rfl : i = m j := (m.symm_apply_eq.mp (Fin.ext h))
      exact ⟨t,p,q⟩,fun r => ⟨_,congrArg Fin.val (m.symm_apply_apply j),r⟩⟩⟩
  let w : Material g := {
    U := U, closed := a.closed, h := h, n := n ∘ m, rim := fun j => frontier (A (m j))
    separate := fun i j ne => (a.sep (m.injective.ne ne)).mono (a.c _).room.closed.frontier_subset
      (a.c _).room.closed.frontier_subset
    border := a.border.trans (m.surjective.iUnion_comp (fun i => frontier (A i))).symm
    whole := by
      intro z
      rw [← compl_empty_iff]
      rw [a.holes]
      exact eq_empty_of_forall_notMem fun _ k => by
        obtain ⟨i,_⟩ := mem_iUnion.mp k; have := (m.symm i).isLt; omega
    region := fun one => a.alone (m ⟨0,by omega⟩) (fun j => m.symm_apply_eq.mp (Fin.ext (by
      have := (m.symm j).isLt; dsimp; omega)))
    r := T, names := name, clear := safe.clear a.closed, both := a.both }
  choose k emb eq radial using fun i => (a.c i).cap
  have edge (i) : k i '' sphere 0 1 = frontier (A i) := by
    rw [← eq,disk,Paint.image_edge (emb _) (isCompact_closedBall _ _),frontier_closedBall _ one_ne_zero]
  have inner (i) : k i '' ball 0 1 = interior (A i) := by rw [← eq,Paint.Radial.inside (emb _) one_pos]
  let C : Caps w := {
    k := k ∘ m, emb := fun _ => emb _, rim := fun _ => edge _
    sep := fun i j n => (a.sep (m.injective.ne n)).mono ((inner _).subset.trans interior_subset)
      ((inner _).subset.trans interior_subset)
    outside := (iUnion_congr (fun j => inner (m j))).trans ((m.surjective.iUnion_comp
      (fun i => interior (A i))).trans a.holes.symm) }
  refine ⟨w,⟨safe,C,fun _ => radial _,?_⟩,rfl,rfl,fun i => ⟨?_,fun z => ⟨i,rfl,z,rfl,rfl⟩⟩⟩
  · intro j
    change Bearing.Guided (disk (k (m j)) 1) (e (m j))
    rw [eq]; exact (a.c _).guided
  intro j h
  exact congrArg (fun v => frontier (A v)) (m.eq_symm_apply.mp (Fin.ext h))

#print axioms realize

end Punch
end Diao.Material
end
