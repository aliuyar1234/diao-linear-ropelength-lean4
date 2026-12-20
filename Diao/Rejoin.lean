module

public import Diao.Surgery

/-!
Inverse cut with an auxiliary coordinate. The seam test is pointwise
on the two distinct copies of the rim, not just on labeled ends. Use
`Unit` for the ordinary sphere and a closed interval for a thickening.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Surgery

abbrev Axis := Icc (-1:ℝ) 1
abbrev Cylinder := Rim × Axis
abbrev Parts := Disc ⊕ Disc ⊕ Cylinder

def belt (b : Band) (p : Cylinder) := b (p.1,p.2)

variable {b : Band} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

def Division.read (d : Division b) : Parts → Sphere :=
  Sum.elim d.left.disc (Sum.elim d.right.disc (belt b))

namespace Division

variable (d : Division b) (hb : IsOpenEmbedding b)

include hb in
lemma continuous : Continuous d.read :=
  d.left.emb.continuous.sumElim (d.right.emb.continuous.sumElim
    (hb.continuous.comp (continuous_fst.prodMk continuous_snd.subtypeVal)))

lemma onto : Surjective d.read := by
  intro y
  have mem := d.cover.symm.subset (mem_univ y)
  rcases mem with ((⟨x,rfl⟩|⟨x,rfl⟩)|⟨⟨x,t⟩,⟨_,ht⟩,rfl⟩)
  · exact ⟨.inl x,rfl⟩
  · exact ⟨.inr (.inl x),rfl⟩
  exact ⟨.inr (.inr (x,⟨t,ht⟩)),rfl⟩

include hb in
theorem left_edge (a : Disc) (p : Cylinder) : d.left.disc a = belt b p ↔
    a = rim p.1 ∧ (p.2:ℝ) = -1 := by
  constructor
  · intro eq
    have h := (d.left.test hb.injective p.1 p.2).mp ⟨a,eq⟩
    have e := h.resolve_left (not_lt.mpr p.2.property.1)
    exact ⟨d.left.emb.injective (eq.trans (by rw [belt,e,d.left.match_rim])),e⟩
  rintro ⟨rfl,e⟩; rw [d.left.match_rim,belt,e]

include hb in
theorem right_edge (a : Disc) (p : Cylinder) : d.right.disc a = belt b p ↔
    a = rim p.1 ∧ (p.2:ℝ) = 1 := by
  constructor
  · intro eq
    have h := (d.right.test hb.injective p.1 p.2).mp ⟨a,eq⟩
    have e := h.resolve_left (not_lt.mpr p.2.property.2)
    exact ⟨d.right.emb.injective (eq.trans (by rw [belt,e,d.right.match_rim])),e⟩
  rintro ⟨rfl,e⟩; rw [d.right.match_rim,belt,e]

end Division

/-- A physical replacement of the three pieces. Equality is tested only
between pairs of pieces in this one join, including different levels. -/
structure Blocks (Y X : Type*) [TopologicalSpace Y] [TopologicalSpace X] where
  left : C(Disc × Y,X)
  right : C(Disc × Y,X)
  band : C(Cylinder × Y,X)
  il : Injective left
  ir : Injective right
  ib : Injective band
  gap : ∀ p q, left p ≠ right q
  seamL : ∀ a p s t, left (a,s) = band (p,t) ↔ (a = rim p.1 ∧ (p.2:ℝ) = -1) ∧ s = t
  seamR : ∀ a p s t, right (a,s) = band (p,t) ↔ (a = rim p.1 ∧ (p.2:ℝ) = 1) ∧ s = t

namespace Blocks

variable (w : Blocks Y X)

def join : Parts × Y → X := fun z =>
  Sum.elim w.left (Sum.elim w.right w.band)
    ((Homeomorph.sumProdDistrib : (Disc ⊕ Disc ⊕ Cylinder) × Y ≃ₜ _).trans
      ((Homeomorph.refl _).sumCongr Homeomorph.sumProdDistrib) z)

lemma continuous : Continuous w.join :=
  (w.left.continuous.sumElim (w.right.continuous.sumElim w.band.continuous)).comp
    (Homeomorph.continuous _)

theorem collision (d : Division b) (hb : IsOpenEmbedding b) (i j : Parts) (s t : Y) :
    w.join (i,s) = w.join (j,t) ↔ d.read i = d.read j ∧ s = t := by
  have ib : Injective (belt b) := by
    intro p q h
    obtain ⟨l,r⟩ := Prod.mk.inj (hb.injective h)
    exact Prod.ext l (Subtype.ext r)
  have gap (a c : Disc) : d.left.disc a ≠ d.right.disc c := fun e =>
    disjoint_left.mp d.separate ⟨a,e⟩ ⟨c,rfl⟩
  rcases i with a|a|p <;> rcases j with c|c|q
  · exact w.il.eq_iff.trans (Prod.mk.injEq .. |>.to_iff |>.trans
      (and_congr_left' d.left.emb.injective.eq_iff.symm))
  · exact iff_of_false (w.gap _ _) (fun h => gap a c h.1)
  · exact (w.seamL a q s t).trans (and_congr_left' (d.left_edge hb _ _).symm)
  · exact iff_of_false (w.gap _ _).symm (fun h => gap c a h.1.symm)
  · exact w.ir.eq_iff.trans (Prod.mk.injEq .. |>.to_iff |>.trans
      (and_congr_left' d.right.emb.injective.eq_iff.symm))
  · exact (w.seamR a q s t).trans (and_congr_left' (d.right_edge hb _ _).symm)
  · exact eq_comm.trans ((w.seamL c p t s).trans (and_congr
      ((d.left_edge hb _ _).symm.trans eq_comm) eq_comm))
  · exact eq_comm.trans ((w.seamR c p t s).trans (and_congr
      ((d.right_edge hb _ _).symm.trans eq_comm) eq_comm))
  exact w.ib.eq_iff.trans (Prod.mk.injEq .. |>.to_iff |>.trans (and_congr_left' ib.eq_iff.symm))

/-- There is one embedded sphere (or spherical shell), with the specified
action on *all* labels. Thus the same map works for all marked subsets,
including split disks, empty lists and disconnected diagrams. -/
theorem rejoin [CompactSpace Y] [T2Space Y] [T2Space X] (d : Division b) (hb : IsOpenEmbedding b) :
    ∃ F : Sphere × Y → X, IsClosedEmbedding F ∧
      (∀ i s, F (d.read i,s) = w.join (i,s)) ∧
      ∀ K : Set (Parts × Y), F '' (Prod.map d.read id '' K) = w.join '' K := by
  let f : C(Parts × Y,Sphere × Y) := ⟨Prod.map d.read id,(d.continuous hb).prodMap continuous_id⟩
  let g : C(Parts × Y,X) := ⟨w.join,w.continuous⟩
  have surj : Surjective f := d.onto.prodMap surjective_id
  have q := f.continuous.isClosedMap.isQuotientMap f.continuous surj
  have same : FactorsThrough g f := by
    rintro ⟨i,s⟩ ⟨j,t⟩ e
    exact (w.collision d hb i j s t).mpr (Prod.mk.inj e)
  let F := q.lift g same
  have act (z) : F (f z) = w.join z := DFunLike.congr_fun (q.lift_comp g same) z
  refine ⟨F,F.continuous.isClosedEmbedding ?_,fun i s => act (i,s),fun K => ?_⟩
  · intro x y e
    obtain ⟨⟨i,s⟩,rfl⟩ := surj x
    obtain ⟨⟨j,t⟩,rfl⟩ := surj y
    rw [act,act,w.collision d hb] at e
    exact Prod.ext e.1 e.2
  rw [image_image]
  exact image_congr (fun z _ => act z)

end Blocks

#print axioms Blocks.collision
#print axioms Blocks.rejoin

end Diao.Surgery
end
