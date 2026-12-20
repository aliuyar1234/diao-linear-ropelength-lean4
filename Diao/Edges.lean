module

public import Diao.Shadow
import Mathlib.Topology.LocalAtTarget

/-!
Subdivision on the projection plane. The quotient topology sees all
pieces of the shadow. Away from the vertices it is an embedding of the
disjoint sum of the open edges. We keep loops as whole edges with distinct
start and stop incidences, not as simple arcs with distinct endpoints.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Diagram

variable {D : Diagram} {T : Set Space}

structure Edges (D : Diagram) (T : Set Space) extends Arcs D.knot (D.sites T) where
  finite : (D.sites T).Finite
  count : (D.sites T).ncard = 2*D.n + T.ncard
  regular : Disjoint D.crossings T
  extra : T ⊆ D.shadow

theorem edges (hn : 0 < D.n) (ht : T.Finite) (off : Disjoint D.crossings T)
    (sub : T ⊆ D.shadow) : Nonempty (Edges D T) := by
  obtain ⟨fin,num,⟨a⟩⟩ := D.subdivided hn ht off sub
  exact ⟨a,fin,num,off,sub⟩

namespace Edges

variable (E : Edges D T)

def path (i : D.sites T) (x : ℝ) := foot D.d (E.arc i x)
def openEdge (i : D.sites T) := E.path i '' Ioo 0 1
def closedEdge (i : D.sites T) := E.path i '' Icc 0 1
def draw (p : D.sites T × unitInterval) := E.path p.1 p.2

lemma endpoints (i : D.sites T) : E.path i 0 = foot D.d i ∧
    E.path i 1 = foot D.d (E.following i) := by simp [path,E.start,E.stop]

lemma continuous_path (i) : Continuous (E.path i) := (continuous_foot _).comp (E.cont i)

lemma preconnected (i) : IsPreconnected (E.openEdge i) :=
  isPreconnected_Ioo.image _ (E.continuous_path i).continuousOn

lemma full (i) : closure (E.openEdge i) = E.closedEdge i := by
  have cont := E.continuous_path i
  refine subset_antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
    (isCompact_Icc.image cont).isClosed) ?_
  have sub := image_closure_subset_closure_image (s := Ioo 0 1) cont
  rwa [closure_Ioo zero_ne_one] at sub

lemma continuous_draw : Continuous E.draw := by
  let _ : Finite (D.sites T) := E.finite.to_subtype
  exact continuous_prod_of_discrete_left.mpr fun i => (E.continuous_path i).comp continuous_subtypeVal

lemma range_draw : range E.draw = D.shadow := by
  ext y
  constructor
  · rintro ⟨⟨i,t⟩,rfl⟩
    exact ⟨_,E.contains i t.property,rfl⟩
  rintro ⟨x,hx,rfl⟩
  rw [← E.cover] at hx
  obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp hx
  exact ⟨⟨i,s,hs.1,hs.2.le⟩,rfl⟩

theorem quotient : IsQuotientMap (fun p => (⟨E.draw p,
    E.range_draw ▸ mem_range_self p⟩ : D.shadow)) := by
  let _ : Finite (D.sites T) := E.finite.to_subtype
  have hc := E.continuous_draw.subtype_mk (fun p => show E.draw p ∈ D.shadow from
    E.range_draw ▸ mem_range_self p)
  apply hc.isClosedMap.isQuotientMap hc
  rintro ⟨x,hx⟩
  obtain ⟨p,rfl⟩ := E.range_draw.symm.subset hx
  exact ⟨p,rfl⟩

private lemma site {x : Space} (hx : x ∈ D.knot) :
    x ∈ D.sites T ↔ foot D.d x ∈ D.crossings ∪ T := by
  constructor
  · rintro (h|h)
    · exact .inl ⟨_,h,rfl⟩
    exact .inr h.2
  rintro (⟨y,hy,eq⟩|h)
  · rcases eq_or_ne y x with rfl|ne
    · exact .inl hy
    exact .inl (D.mem_visits.mpr ⟨hx,y,(D.mem_visits.mp hy).1,ne,eq⟩)
  exact .inr ⟨hx,h⟩

lemma off_iff (i) {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) :
    E.path i s ∉ D.crossings ∪ T ↔ s ∈ Ioo (0:ℝ) 1 := by
  rw [path,← site (E.contains i h)]
  refine ⟨fun n => ⟨h.1.lt_of_ne ?_,h.2.lt_of_ne ?_⟩,E.interior i s⟩
  · rintro rfl; exact n (by rw [E.start]; exact i.property)
  rintro rfl; exact n (by rw [E.stop]; exact (E.following i).property)

theorem unique_off {i j : D.sites T} {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (e : E.path i s = E.path j t) : i = j ∧ s = t := by
  apply E.unique _ _ _ ⟨hs.1.le,hs.2⟩ _ ⟨ht.1.le,ht.2⟩
  by_contra ne
  exact E.interior i s hs (.inl (D.mem_visits.mpr ⟨E.contains _ (Ioo_subset_Icc_self hs),_,
    E.contains _ (Ioo_subset_Icc_self ht),Ne.symm ne,e.symm⟩))

theorem embedding : IsClosedEmbedding ((D.crossings ∪ T)ᶜ.restrictPreimage E.draw) := by
  let _ : Finite (D.sites T) := E.finite.to_subtype
  refine .of_continuous_injective_isClosedMap E.continuous_draw.restrictPreimage ?_
    (E.continuous_draw.isClosedMap.restrictPreimage _)
  rintro ⟨⟨i,s⟩,hi⟩ ⟨⟨j,t⟩,hj⟩ e
  obtain ⟨a,b⟩ := E.unique_off ((E.off_iff i s.property).mp hi)
    ((E.off_iff j t.property).mp hj) (congrArg Subtype.val e)
  exact Subtype.ext (Prod.ext a (Subtype.ext b))

theorem disjoint : univ.PairwiseDisjoint E.openEdge := by
  rw [pairwiseDisjoint_iff]
  rintro i _ j _ ⟨x,⟨s,hs,rfl⟩,t,ht,e⟩
  exact (E.unique_off hs ht e.symm).1

theorem exhaust : (⋃ i, E.openEdge i) = D.shadow \ (D.crossings ∪ T) := by
  ext x
  rw [← E.range_draw]
  constructor
  · intro h
    obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp h
    have ok := Ioo_subset_Icc_self hs
    exact ⟨⟨⟨i,s,ok⟩,rfl⟩,(E.off_iff i ok).mpr hs⟩
  rintro ⟨⟨⟨i,s⟩,rfl⟩,off⟩
  exact mem_iUnion.mpr ⟨i,s,(E.off_iff i s.property).mp off,rfl⟩

open scoped Classical in
/-- Both directed degrees are two at a crossing and one at an extra
point. A loop contributes one start and one stop even at a cut. -/
theorem incidences (x : Space) (hx : x ∈ D.crossings ∪ T) :
    let k := if x ∈ D.crossings then 2 else 1
    {i | E.path i 0 = x}.ncard = k ∧ {i | E.path i 1 = x}.ncard = k := by
  classical
  let J := {i : D.sites T | foot D.d i = x}
  have tally : J.ncard = if x ∈ D.crossings then 2 else 1 := by
    split_ifs with h
    · obtain ⟨y,hy,ey⟩ := D.signs.1.surjOn h
      obtain ⟨z,hz,ez⟩ := D.signs.2.surjOn h
      let a : D.sites T := ⟨y,.inl (D.split.symm ▸ mem_union_left _ hy)⟩
      let b : D.sites T := ⟨z,.inl (D.split.symm ▸ mem_union_right _ hz)⟩
      have ne : y ≠ z := fun eq => disjoint_left.mp D.separate (eq ▸ hy) hz
      have pair : J = {a,b} := by
        ext i
        constructor
        · intro hi
          have mem : (i:Space) ∈ D.knot := E.start i ▸ E.contains i (left_mem_Icc.mpr zero_le_one)
          have two := D.regular.eq_or_eq_or_eq_of_apply_eq hy.1 hz.1 mem (ey.trans ez.symm)
            (ey.trans (Eq.symm hi))
          exact (two.resolve_left ne).imp (fun e => Subtype.ext e.symm) (fun e => Subtype.ext e.symm)
        rintro (e|e)
        · exact Eq.symm e ▸ (show a ∈ J from ey)
        exact Eq.symm (show i = b from e) ▸ (show b ∈ J from ez)
      rw [pair,ncard_pair (fun eq => ne (congrArg Subtype.val eq))]
    have ht := hx.resolve_left h
    have bij := (D.singles E.regular E.extra).1
    obtain ⟨y,hy,ey⟩ := bij.surjOn ht
    let a : D.sites T := ⟨y,.inr hy⟩
    have one : J = {a} := by
      ext i
      constructor
      · intro hi
        have added := i.property.resolve_left fun hv => h ⟨_,hv,hi⟩
        exact Subtype.ext (bij.injOn added hy ((show foot D.d i = x from hi).trans ey.symm))
      rintro rfl; exact ey
    rw [one,ncard_singleton]
  have bij : BijOn E.following {i | E.path i 1 = x} J := by
    refine ⟨fun i hi => (E.endpoints i).2.symm.trans hi,E.following.injective.injOn,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := E.following.surjective i
    exact ⟨j,(E.endpoints j).2.trans hi,rfl⟩
  exact ⟨by simpa only [fun i => (E.endpoints i).1,J] using tally,bij.ncard_eq.trans tally⟩

end Edges

#print axioms edges
#print axioms Edges.quotient
#print axioms Edges.embedding
#print axioms Edges.disjoint
#print axioms Edges.exhaust
#print axioms Edges.incidences

end Diao.Diagram
end
