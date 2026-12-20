module

public import Diao.Spherical

/-!
Cut a projection transversely in a given bicollar. We do not postulate
the edges on either side, or that every hit becomes an end on both sides.
Transversality here means there is an actual little transverse interval
in the shadow, in the coordinates of the bicollar.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Diagram

open Surgery
variable {D : Diagram} {T U V : Set Space} {b : Band}

namespace Edges

variable (E : Edges D T)

def indices (U : Set Space) := {i | E.openEdge i ⊆ U}
def portion (U : Set Space) := ⋃ i ∈ E.indices U, E.closedEdge i

lemma compact_portion (U) : IsCompact (E.portion U) := by
  let _ : Finite (D.sites T) := E.finite.to_subtype
  exact (E.indices U).toFinite.isCompact_biUnion fun i _ => isCompact_Icc.image (E.continuous_path i)

lemma closed_sub (i) : E.closedEdge i ⊆ D.shadow := by
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨_,E.contains i ht,rfl⟩

lemma portion_sub (U) : E.portion U ⊆ D.shadow :=
  iUnion₂_subset (fun i _ => E.closed_sub i)

lemma unique_side (h : Disjoint U V) : Disjoint (E.indices U) (E.indices V) := by
  rw [disjoint_left]
  intro i hu hv
  have z : E.path i (1/2) ∈ E.openEdge i := ⟨_,by norm_num,rfl⟩
  exact disjoint_left.mp h (hu z) (hv z)

lemma all_sides (hu : IsOpen U) (hv : IsOpen V) (dis : Disjoint U V)
    (sub : D.shadow \ T ⊆ U ∪ V) : E.indices U ∪ E.indices V = univ := by
  apply eq_univ_of_forall
  intro i
  apply (E.preconnected i).subset_or_subset hu hv dis
  intro x hx
  have hit := E.exhaust.subset (mem_iUnion.mpr ⟨i,hx⟩)
  exact sub ⟨hit.1,fun e => hit.2 (.inr e)⟩

lemma outside (hv : IsOpen V) (dis : Disjoint U V) : Disjoint (E.portion U) V := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨i,hi,e⟩ := mem_iUnion₂.mp hx
  rw [← E.full i] at e
  exact disjoint_left.mp ((dis.mono_left hi).closure_left hv) e hy

theorem pieces (all : E.indices U ∪ E.indices V = univ) :
    E.portion U ∪ E.portion V = D.shadow := by
  refine subset_antisymm (union_subset (E.portion_sub U) (E.portion_sub V)) ?_
  intro x hx
  obtain ⟨⟨i,s⟩,rfl⟩ := E.range_draw.symm.subset hx
  have mem : E.draw (i,s) ∈ E.closedEdge i := ⟨_,s.property,rfl⟩
  rcases all.symm.subset (mem_univ i) with hi|hi
  · exact .inl (mem_iUnion₂.mpr ⟨i,hi,mem⟩)
  exact .inr (mem_iUnion₂.mpr ⟨i,hi,mem⟩)

/-- To show that the hit is actually in a closed edge of this side,
take a limit of points in the strict side. Finiteness prevents leakage. -/
theorem approaching (all : E.indices U ∪ E.indices V = univ) (hu : IsOpen U)
    (dis : Disjoint U V) {x : Space} (hx : x ∈ D.shadow)
    (lim : D.upper x ∈ closure (D.upper '' (D.shadow ∩ U))) : x ∈ E.portion U := by
  have sub : D.shadow ∩ U ⊆ E.portion U := by
    intro y hy
    exact ((E.pieces all).symm.subset hy.1).resolve_right
      fun h => disjoint_left.mp (E.outside hu dis.symm) h hy.2
  have mem := closure_minimal (image_mono (f := D.upper) sub)
    ((E.compact_portion U).image D.continuous_upper).isClosed lim
  obtain ⟨z,hz,e⟩ := mem
  exact D.upper_inj (E.portion_sub U hz) hx e ▸ hz

theorem endpoint {x : Space} (hx : x ∈ T) (inU : x ∈ E.portion U) :
    ∃ i ∈ E.indices U, E.path i 0 = x ∨ E.path i 1 = x := by
  obtain ⟨i,hi,t,ht,rfl⟩ := mem_iUnion₂.mp inU
  refine ⟨i,hi,?_⟩
  rcases ht.1.eq_or_lt with e|lo
  · exact .inl (congrArg _ e)
  rcases ht.2.eq_or_lt with e|up
  · exact .inr (congrArg _ e.symm)
  exact ((E.off_iff i ht).mpr ⟨lo,up⟩ (.inr hx)).elim

theorem single_end (dis : Disjoint U V) {x : Space} (hx : x ∈ T)
    (inU : x ∈ E.portion U) (inV : x ∈ E.portion V) :
    ∃! i, i ∈ E.indices U ∧ (E.path i 0 = x ∨ E.path i 1 = x) := by
  classical
  let _ : Finite (D.sites T) := E.finite.to_subtype
  have count := E.incidences x (.inr hx)
  simp only [ite_eq_right (show x ∉ D.crossings from fun h => disjoint_left.mp E.regular h hx)] at count
  have first {i j} (a : E.path i 0 = x) (b : E.path j 0 = x) : i = j :=
    (ncard_le_one_iff (s := {i | E.path i 0 = x})).mp count.1.le a b
  have last {i j} (a : E.path i 1 = x) (b : E.path j 1 = x) : i = j :=
    (ncard_le_one_iff (s := {i | E.path i 1 = x})).mp count.2.le a b
  obtain ⟨i,hi,at_i⟩ := E.endpoint hx inU
  obtain ⟨j,hj,at_j⟩ := E.endpoint hx inV
  have diff {k} (hk : k ∈ E.indices U) : k ≠ j :=
    fun e => disjoint_left.mp (E.unique_side dis) (e ▸ hk) hj
  refine ⟨i,⟨hi,at_i⟩,?_⟩
  rintro k ⟨hk,at_k⟩
  rcases at_j with j₀|j₁
  · exact last (at_k.resolve_left fun e => diff hk (first e j₀))
      (at_i.resolve_left fun e => diff hi (first e j₀))
  exact first (at_k.resolve_right fun e => diff hk (last e j₁))
    (at_i.resolve_right fun e => diff hi (last e j₁))

end Edges

def hits (D : Diagram) (b : Band) := D.shadow ∩ D.upper ⁻¹' range (slice b 0)

structure Transverse (D : Diagram) (b : Band) : Prop where
  band : IsOpenEmbedding b
  finite : (D.hits b).Finite
  miss : Disjoint D.crossings (D.hits b)
  cross : ∀ x ∈ D.hits b, ∃ z : Surgery.Rim, ∃ r > (0:ℝ), D.upper x = b (z,0) ∧
    ∀ t ∈ Ioo (-r) r, b (z,t) ∈ D.upper '' D.shadow

/-- Each cap carries the closed edges assigned to its own open side. -/
structure Partition (D : Diagram) (b : Band) where
  E : D.Edges (D.hits b)
  A : Cap b 0 (Iio 0)
  B : Cap b 0 (Ioi 0)
  gap : Disjoint A.side B.side
  split : (range (slice b 0))ᶜ = A.side ∪ B.side
  everything : E.indices (D.upper ⁻¹' A.side) ∪ E.indices (D.upper ⁻¹' B.side) = univ
  both : E.portion (D.upper ⁻¹' A.side) ∩ E.portion (D.upper ⁻¹' B.side) = D.hits b

theorem Transverse.partition (h : D.Transverse b) (hn : 0 < D.n) : Nonempty (D.Partition b) := by
  obtain ⟨E⟩ := edges hn h.finite h.miss inter_subset_left
  obtain ⟨A,B,gap,split⟩ := Surgery.cut h.band 0
  let U := D.upper ⁻¹' A.side
  let V := D.upper ⁻¹' B.side
  have hu : IsOpen U := A.opened.preimage D.continuous_upper
  have hv : IsOpen V := B.opened.preimage D.continuous_upper
  have dis : Disjoint U V := gap.preimage _
  have sub : D.shadow \ D.hits b ⊆ U ∪ V := fun _ hx => split.subset
    (show D.upper _ ∉ range (slice b 0) from fun e => hx.2 ⟨hx.1,e⟩)
  have all := E.all_sides hu hv dis sub
  refine ⟨E,A,B,gap,split,all,subset_antisymm ?_ ?_⟩
  · rintro x ⟨hx,hy⟩
    by_contra miss
    rcases sub ⟨E.portion_sub U hx,miss⟩ with i|i
    · exact disjoint_left.mp (E.outside hu dis.symm) hy i
    exact disjoint_left.mp (E.outside hv dis) hx i
  intro x hx
  obtain ⟨z,r,hr,e,arc⟩ := h.cross x hx
  have c : Continuous (fun t => b (z,t)) := h.band.continuous.comp (continuous_const.prodMk continuous_id)
  have approach (W : Set Sphere) (I : Set ℝ) (subI : I ⊆ Ioo (-r) r) (endI : 0 ∈ closure I)
      (dir : ∀ t ∈ I, b (z,t) ∈ W) : D.upper x ∈ closure (D.upper '' (D.shadow ∩ D.upper ⁻¹' W)) := by
    rw [e]
    refine (closure_mono ?_) (image_closure_subset_closure_image c (mem_image_of_mem _ endI))
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨y,hy,eq⟩ := arc t (subI ht)
    exact ⟨y,⟨hy,show D.upper y ∈ W by rw [eq]; exact dir t ht⟩,eq⟩
  constructor
  · exact E.approaching all hu dis hx.1 (approach A.side (Ioo (-r) 0)
      (Ioo_subset_Ioo_right hr.le) (by rw [closure_Ioo (by linarith)]; exact ⟨by linarith,le_rfl⟩)
      (fun t ht => (A.inside z t).mpr ht.2))
  exact E.approaching ((union_comm _ _).trans all) hv dis.symm hx.1 (approach B.side (Ioo 0 r)
    (Ioo_subset_Ioo_left (by linarith)) (by rw [closure_Ioo hr.ne]; exact ⟨le_rfl,hr.le⟩)
    (fun t ht => (B.inside z t).mpr ht.1))

#print axioms Edges.pieces
#print axioms Edges.single_end
#print axioms Transverse.partition

end Diao.Diagram
end
