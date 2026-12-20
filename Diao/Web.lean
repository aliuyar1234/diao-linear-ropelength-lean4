module

public import Diao.Paint

/-!
Extend an embedded network across the cells it bounds. To keep an edge
off the filled side of a cell, it suffices to be able to follow it to
the exterior rim without touching that cell's boundary. The whole
construction is relative to the specified parametrization of the net.
-/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao.Paint

open Diagram (Grid)
open Surgery (Sphere)

structure ClosedCell (K : Set Grid) : Prop where
  compact : IsCompact K
  jordan : TauCeti.IsJordanCurve (frontier K)
  connected : IsPreconnected (interior K)
  dense : closure (interior K) = K

theorem ClosedCell.of_convex {K : Set Grid} (c : IsCompact K) (v : Convex ℝ K)
    (n : (interior K).Nonempty) : ClosedCell K :=
  ⟨c,cell c v n,v.interior.isPreconnected,
    (v.closure_interior_eq_closure_of_nonempty_interior n).trans c.isClosed.closure_eq⟩

structure Web {ι : Type} (M W : Set Grid) (cell : ι → Set Grid) : Prop where
  compact : IsCompact M
  filled : (interior M).Nonempty
  rim : frontier M ⊆ W
  cover : (⋃ i, cell i) = M
  shape : ∀ i, ClosedCell (cell i)
  border : ∀ i, W ∩ cell i = frontier (cell i)
  separate : ∀ i j, i ≠ j → cell i ∩ cell j ⊆ W
  distinct : Injective (fun i => frontier (cell i))
  exits : ∀ i, ∀ x ∈ W \ frontier (cell i), ∃ A ⊆ W \ frontier (cell i),
    x ∈ A ∧ IsPreconnected A ∧ (A ∩ frontier M).Nonempty

variable {ι : Type} {M W : Set Grid} {C : ι → Set Grid} {U : Set Sphere}
  {f : Grid → Sphere}

lemma Web.closed (w : Web M W C) (i) : IsCompact (C i) := (w.shape i).compact

theorem Web.paint [Finite ι] (w : Web M W C) (ex : IsConnected Uᶜ) (con : IsPreconnected (interior U))
    (cf : ContinuousOn f W) (inj : InjOn f W) (sub : MapsTo f W U) (rim : f '' frontier M = frontier U) :
    ∃ e : Grid → Sphere, ContinuousOn e M ∧ InjOn e M ∧ EqOn e f (W ∩ M) ∧ e '' M = U := by
  classical
  have part (i) : frontier (C i) ⊆ W := (w.border i).symm.subset.trans inter_subset_left
  choose j emb fit inU using fun i => fill (w.closed i) (w.shape i).jordan
    (cf.mono (part i)) (inj.mono (part i)) ex (sub.mono_left (part i))
  let V (i) := j i '' C i
  have cl (i) : IsClosed (V i) := ((w.closed i).image (emb i).continuous).isClosed
  have fs (i) : frontier (V i) = f '' frontier (C i) :=
    (inside (w.closed i) (emb i).continuous.continuousOn (emb i).injective.injOn).2.symm.trans
      (fit i).image_eq
  have int (i) : interior (V i) = j i '' interior (C i) :=
    (inside (w.closed i) (emb i).continuous.continuousOn (emb i).injective.injOn).1.symm
  have avoids (i) : Disjoint (interior (V i)) (f '' W) := by
    rw [disjoint_left]
    rintro _ h ⟨x,hx,rfl⟩
    by_cases d : x ∈ frontier (C i)
    · exact disjoint_left.mp disjoint_interior_frontier h ((fs i).symm.subset (mem_image_of_mem f d))
    obtain ⟨A,subA,mem,conn,y,hy,edge⟩ := w.exits i x ⟨hx,d⟩
    have off : Disjoint (f '' A) (frontier (V i)) := by
      rw [fs,disjoint_left]
      rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
      exact (subA hu).2 (inj (part i hv) (subA hu).1 e ▸ hv)
    have out : f y ∉ V i := by
      intro m
      have ext : f y ∈ frontier U := rim.subset (mem_image_of_mem _ edge)
      exact disjoint_left.mp off (mem_image_of_mem f hy) ⟨subset_closure m,
        fun a => ext.2 (interior_mono (inU i) a)⟩
    have conA := conn.image f (cf.mono (subA.trans sdiff_subset))
    exact disjoint_left.mp (side conA (cl i) off (mem_image_of_mem f hy) out)
      (mem_image_of_mem f mem) (interior_subset h)
  have nested (i k) {z} (hi : z ∈ interior (V i)) (hk : z ∈ V k) : V i ⊆ V k := by
    have hci : IsPreconnected (interior (V i)) := by
      rw [int]; exact (w.shape i).connected.image _ (emb i).continuous.continuousOn
    have off : Disjoint (interior (V i)) (frontier (V k)) :=
      (avoids i).mono_right ((fs k).subset.trans (image_mono (part k)))
    have h : interior (V i) ⊆ V k := fun _ hx => by_contra fun n =>
      disjoint_left.mp (side hci (cl k) off hx n) hi hk
    have d := image_closure_subset_closure_image (s := interior (C i)) (emb i).continuous
    rw [(w.shape i).dense,← int] at d
    exact d.trans (closure_minimal h (cl k))
  have across {i k x y} (hx : x ∈ C i) (hy : y ∈ C k) (e : j i x = j k y) : x = y := by
    have incident (a b p q) (hp : p ∈ C a) (hq : q ∈ C b) (eq : j a p = j b q)
        (d : a ≠ b) : p ∈ frontier (C a) := by
      refine ⟨subset_closure hp,fun h => ?_⟩
      have ha : j a p ∈ interior (V a) := (int a).symm.subset (mem_image_of_mem _ h)
      have hb : j a p ∈ V b := ⟨_,hq,eq.symm⟩
      have m : j a p ∈ interior (V b) := by_contra fun n => disjoint_left.mp (avoids a) ha
        (image_mono (part b) ((fs b).subset ⟨subset_closure hb,n⟩))
      have same := subset_antisymm (nested a b ha hb) (nested b a m (interior_subset ha))
      exact d (w.distinct ((inj.image_eq_image_iff (part a) (part b)).mp
        (by rw [← fs,← fs,same])))
    by_cases d : i = k
    · subst k; exact (emb i).injective e
    have a := incident _ _ _ _ hx hy e d
    have b := incident _ _ _ _ hy hx e.symm (Ne.symm d)
    exact inj (part _ a) (part _ b) (((fit i a).symm.trans e).trans (fit k b))
  let e (x) := if hx : x ∈ ⋃ i, C i then j (mem_iUnion.mp hx).choose x else f x
  have agree (i) : EqOn e (j i) (C i) := by
    intro x hx
    have h := mem_iUnion.mpr ⟨i,hx⟩
    rw [show e x = _ from dite_eq_left h]
    let a := (mem_iUnion.mp h).choose
    have m : x ∈ C a := (mem_iUnion.mp h).choose_spec
    by_cases d : a = i
    · exact congrArg (fun k => j k x) d
    have p := w.separate a i d ⟨m,hx⟩
    exact (fit a ((w.border a).subset ⟨p,m⟩)).trans (fit i ((w.border i).subset ⟨p,hx⟩)).symm
  have ce : ContinuousOn e M := w.cover ▸ (locallyFinite_of_finite C).continuousOn_iUnion
    (fun i => (w.closed i).isClosed) (fun i => (emb i).continuous.continuousOn.congr (agree i))
  have ie : InjOn e M := by
    intro x hx y hy eq
    obtain ⟨i,hi⟩ := mem_iUnion.mp (w.cover.symm.subset hx)
    obtain ⟨k,hk⟩ := mem_iUnion.mp (w.cover.symm.subset hy)
    exact across hi hk (((agree i hi).symm.trans eq).trans (agree k hk))
  have web : EqOn e f (W ∩ M) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (w.cover.symm.subset hx.2)
    exact (agree i hi).trans (fit i ((w.border i).subset ⟨hx.1,hi⟩))
  have into : e '' M ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (w.cover.symm.subset hx)
    exact inU i ⟨x,hi,(agree i hi).symm⟩
  exact ⟨e,ce,ie,web,covers w.compact w.filled ce ie into con
    ((web.mono (subset_inter w.rim w.compact.isClosed.frontier_subset)).image_eq.trans rim)⟩

#print axioms Web.paint

end Diao.Paint
end
