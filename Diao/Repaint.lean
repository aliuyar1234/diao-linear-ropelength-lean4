module

public import Diao.Loops

/-! Use the escape criterion to fill the whole marked disk.
The hub must cover the aperture, since the common outer boundary
lies on the other side of its rim. -/

@[expose] public section

open Function Set Topology Metric

noncomputable section
namespace Diao.Paint.Radial.Contacts
open Plot (Phase DialSquare)
open Diagram (Grid)
open Surgery (Sphere)
open Division (M hub P net part one two)

variable {k : ℂ → Sphere} {R : ℝ} {A : Set Sphere} {Z : Set Phase}
  (c : Contacts k R A Z) (u : DialSquare)

private lemma map_net (emb : IsOpenEmbedding k) (d : Aperture k R A) (fin : Z.Finite) :
    ∃ g : Grid → Sphere, ContinuousOn g (net u Z) ∧ InjOn g (net u Z) ∧
    MapsTo g (net u Z) (disk k R) ∧ ∀ s z, (s,z) ∈ loops Z → g (P u s z) = c.route (s,z) := by
  let j := fun p : ℝ × Phase => P u p.1 p.2
  have i : InjOn j (loops Z) := by
    intro x a y b h
    obtain ⟨s,t⟩ := Division.eq u (Division.pos a.1) (Division.pos b.1) h
    exact Prod.ext s t
  have e : range ((loops Z).domRestrict j) = net u Z := by
    rw [range_domRestrict]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x,h,rfl⟩; exact ⟨_,h.1,_,rfl,h.2⟩
    rintro _ ⟨s,h,z,rfl,m⟩; exact ⟨(s,z),⟨h,m⟩,rfl⟩
  let _ : CompactSpace (loops Z) := isCompact_iff_compactSpace.mp (compact fin)
  let _ : Nonempty Sphere := ⟨k 0⟩
  obtain ⟨g,cg,ig,full,ev⟩ := factor (Division.cont u).continuousOn.domRestrict
    (c.continuous emb fin).domRestrict e (fun x y => (i.eq_iff x.property y.property).trans
      ((c.injective emb d.closed).eq_iff x.property y.property).symm)
  rw [range_domRestrict] at full
  exact ⟨g,cg,ig,mapsTo_iff_image_subset.mpr (full.subset.trans (mapsTo_iff_image_subset.mp (c.into d))),
    fun s z m => ev ⟨(s,z),m⟩⟩

lemma frame {r : ℝ} (h : 0 < r) : frontier (closedBall (0:Grid) r) = range (P u r) := by
  rw [frontier_closedBall _ h.ne']
  exact subset_antisymm (fun _ m => Division.angle u h (mem_sphere_zero_iff_norm.mp m))
    (range_subset_iff.mpr fun _ => mem_sphere_zero_iff_norm.mpr (Division.radius u h _))

private lemma centre (emb : IsOpenEmbedding k) (h : 0 < R) (d : Aperture k R A) {e : Grid → Sphere}
    (ce : ContinuousOn e M) (ie : InjOn e M) (inward : e '' frontier hub = frontier A)
    (outward : e '' frontier M = frontier (disk k R)) : e '' hub = A := by
  have sub : hub ⊆ M := closedBall_subset_closedBall (by norm_num)
  have cp := isCompact_closedBall (0:Grid) 1
  have ne : (interior hub).Nonempty := by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.mpr one_pos
  have rim := (Paint.inside cp (ce.mono sub) (ie.mono sub)).2
  rw [inward] at rim
  have ex := exterior d.closed ⟨⟨_,d.origin⟩,d.con⟩ d.jordan
  have off : Disjoint Aᶜ (frontier (e '' hub)) := by
    rw [← rim]; exact disjoint_compl_left.mono_right d.closed.frontier_subset
  let p := point k R 0
  have edge : p ∈ frontier (disk k R) := (border emb h).symm.subset (mem_range_self _)
  have outside : p ∉ A := fun a => edge.2 ((inside emb h).symm.subset (d.small a))
  have out : p ∉ e '' hub := by
    obtain ⟨x,m,s⟩ := outward.symm.subset edge
    rintro ⟨y,n,k⟩
    have same := ie (isClosed_closedBall.frontier_subset m) (sub n) (s.trans k.symm)
    rw [same,frontier_closedBall _ (by norm_num)] at m
    exact (show (1:ℝ) < 2 by norm_num).not_ge ((mem_sphere.mp m).symm.trans_le (mem_closedBall.mp n))
  have dis := side ex.2 (cp.image_of_continuousOn (ce.mono sub)).isClosed off outside out
  exact covers cp ne (ce.mono sub) (ie.mono sub)
    (fun _ m => by_contra fun n => disjoint_left.mp dis n m) d.con inward

theorem paint (emb : IsOpenEmbedding k) (h : 0 < R) (d : Aperture k R A) (fin : Z.Finite)
    (many : 3 ≤ Z.ncard) : ∃ e : Grid → Sphere, ContinuousOn e M ∧ InjOn e M ∧
    e '' M = disk k R ∧ e '' hub = A ∧ ∀ s z, (s,z) ∈ loops Z → e (P u s z) = c.route (s,z) := by
  obtain ⟨a⟩ := Division.exists_for fin many
  let _ := a.fin
  obtain ⟨g,cg,ig,into,ev⟩ := c.map_net u emb d fin
  have outward : g '' frontier M = frontier (disk k R) := by
    rw [frame u two_pos,border emb h,← range_comp]
    exact congrArg range (funext fun z => (ev 2 z ⟨two,.inr (.inl rfl)⟩).trans (c.outer z))
  obtain ⟨e,ce,ie,fit,full⟩ := (a.web u).paint (region emb h).ext (region emb h).con cg ig into outward
  have agree := fit.mono (subset_inter (Subset.refl _) (part u))
  have inward : e '' frontier hub = frontier A := by
    rw [frame u one_pos,← range_comp,← c.full]
    exact congrArg range (funext fun z => (agree (Division.near u z)).trans
      ((ev 1 z ⟨one,.inl rfl⟩).trans (c.inner z)))
  exact ⟨e,ce,ie,full,centre emb h d ce ie inward ((agree.mono (a.web u).rim).image_eq.trans outward),
    fun s z m => (agree ((Division.net_iff u m.1).mpr m.2)).trans (ev _ _ m)⟩

#print axioms paint

end Diao.Paint.Radial.Contacts
end
