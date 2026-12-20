module

public import Diao.Diameter

/-!
Realization of the two types of terminal disks without crossings.
For a single chord the input is only the parametrized shadow, with
endpoints in the prescribed order. We construct the two sectors on
opposite sides, without assuming either one's topology.
-/

@[expose] public section

open Set Topology Function Metric

noncomputable section
namespace Diao.Paint

open Diagram (Grid ray)
open Surgery (Sphere)

variable {D : Diagram} {U : Set Sphere} {n : ℕ} {r : Tape}

structure Region (U : Set Sphere) : Prop where
  closed : IsClosed U
  ext : IsConnected Uᶜ
  con : IsPreconnected (interior U)

private theorem match_border (a : Fringe D n (frontier U) r 0) {e : Label n → Grid}
    (he : IsClosedEmbedding e) (range_e : range e = frame) :
    ∃ j : Grid → Sphere, ContinuousOn j frame ∧ InjOn j frame ∧ j '' frame = frontier U ∧
      ∀ x, j (e x) = a.edge x := by
  have eq (p) (hp : p ∈ frame) : e (invFun e p) = p := invFun_eq (range_e.symm.subset hp)
  have co : ContinuousOn (invFun e) frame := he.isEmbedding.continuousOn_iff.mpr
    (continuousOn_id.congr eq)
  have hit : a.edge ∘ invFun e ∘ e = a.edge := by rw [invFun_comp he.injective,comp_id]
  refine ⟨a.edge ∘ invFun e,a.emb.continuous.comp_continuousOn co,?_,?_,fun x => congrFun hit x⟩
  · intro x hx y hy h
    exact (eq x hx).symm.trans ((congrArg e (a.emb.injective h)).trans (eq y hy))
  rw [← range_e,← range_comp,comp_assoc,hit,a.full]

theorem Region.empty (room : Region U) (a : Fringe D n (frontier U) r 0)
    (blank : Disjoint U (D.upper '' D.knot)) (v : Space → ℝ) : Nonempty (Bowl.Disk D v U r) := by
  obtain ⟨e,he,all,_⟩ := perimeter (by norm_num : (0:ℝ) < 4) n
  obtain ⟨j,cj,ij,bj,_⟩ := match_border a he all
  rw [← border_eq] at cj ij bj
  have cm := chord_web.compact
  have ne := chord_web.filled
  have into : MapsTo j (frontier square) U := mapsTo_iff_image_subset.mpr
    (bj.subset.trans room.closed.frontier_subset)
  obtain ⟨k,emb,fit,sub⟩ := fill cm (cell cm (convex_closedBall _ _) ne) cj ij room.ext into
  have edge := fit.image_eq.trans bj
  have onto := covers cm ne emb.continuous.continuousOn emb.injective.injOn sub room.con edge
  have border : k '' frame = frontier U := border_eq ▸ edge
  rw [← border] at a
  rw [← onto]
  refine Bowl.axes_disk (by norm_num) emb.continuous.continuousOn emb.injective.injOn a ∅
    (fun _ => none) (injOn_empty _) ?_
  intro p hp u
  simp only [notMem_empty,false_and,exists_false,iff_false]
  rintro ⟨x,hx,eq⟩
  exact disjoint_left.mp blank (sub (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hp)))
    ⟨x,hx,congrArg Prod.fst eq⟩

variable {f : ℝ → Sphere}

private theorem chord_paint (room : Region U) (a : Fringe D 2 (frontier U) r 0)
    (cf : ContinuousOn f strip) (inj : InjOn f strip) (path : f '' strip = U ∩ D.upper '' D.knot)
    (pos : f 4 = a.edge (label 0)) (neg : f (-4) = a.edge (label 1)) :
    ∃ k : Grid → Sphere, ContinuousOn k square ∧ InjOn k square ∧ k '' square = U ∧
      ∀ t ∈ strip, k (ray false t) = f t := by
  classical
  obtain ⟨e,he,all,right,left⟩ := two_ends
  obtain ⟨j,cj,ij,bj,match_e⟩ := match_border a he all
  have plus : j (4,0) = f 4 := by rw [← right,match_e,pos]
  have minus : j (-4,0) = f (-4) := by rw [← left,match_e,neg]
  let w := frame.piecewise j (f ∘ Prod.fst)
  have jw : EqOn w j frame := piecewise_eqOn _ _ _
  have fw : EqOn w (f ∘ Prod.fst) chord := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = 0 at hy; subst y
    by_cases m : (x,0) ∈ frame
    · rw [jw m,comp_apply]
      simp only [frame,mem_sphere_zero_iff_norm,Prod.norm_def,norm_zero,Real.norm_eq_abs,
        max_eq_left (abs_nonneg x)] at m
      rcases abs_cases x with h|h
      · rw [show x = 4 by linarith [h.1]]; exact plus
      rw [show x = -4 by linarith [h.1]]; exact minus
    exact piecewise_eq_of_notMem _ _ _ m
  have bw := jw.image_eq.trans bj
  have fit {x} (hx : x ∈ chord) : w x ∈ U ∩ D.upper '' D.knot := by
    rw [fw hx]; exact path.subset (mem_image_of_mem f hx.1)
  have cw := (cj.congr jw).union_of_isClosed ((cf.comp continuousOn_fst
    (show MapsTo Prod.fst chord strip from fun _ hx => hx.1)).congr fw)
    isClosed_sphere (isClosed_Icc.prod isClosed_singleton)
  have cross {p q} (hp : p ∈ frame) (hq : q ∈ chord) (d : w p = w q) : p = q := by
    obtain ⟨x,rfl⟩ := all.symm.subset hp
    rw [jw hp,match_e] at d
    obtain ⟨i,rfl⟩ := (a.marks x).mp (d.symm ▸ (fit hq).2)
    rw [fw hq,comp_apply] at d
    fin_cases i
    · refine right.trans ?_
      exact Prod.ext (inj (by norm_num [strip]) hq.1 (pos.trans d)) (Eq.symm hq.2)
    refine left.trans ?_
    exact Prod.ext (inj (by norm_num [strip]) hq.1 (neg.trans d)) (Eq.symm hq.2)
  have iw : InjOn w (frame ∪ chord) := by
    rintro p (hp|hp) q (hq|hq) d
    · exact ij hp hq ((jw hp).symm.trans (d.trans (jw hq)))
    · exact cross hp hq d
    · exact (cross hq hp d.symm).symm
    rw [fw hp,fw hq] at d
    exact Prod.ext (inj hp.1 hq.1 d) ((show p.2 = 0 from hp.2).trans (Eq.symm hq.2))
  have sw : MapsTo w (frame ∪ chord) U := (mapsTo_iff_image_subset.mpr
    (bw.subset.trans room.closed.frontier_subset)).union (fun _ hx => (fit hx).1)
  obtain ⟨k,ck,ik,ok,onto⟩ := chord_web.paint room.ext room.con cw iw sw (by rw [border_eq,bw])
  refine ⟨k,ck,ik,onto,fun t ht => ?_⟩
  have m : ray false t ∈ chord := ⟨ht,rfl⟩
  exact (ok ⟨.inr m,square_eq.symm.subset ⟨ht,by norm_num [ray,strip]⟩⟩).trans (fw m)

theorem Region.chord {g : D.Guard} (room : Region U) (h : g.Lift) (off : Disjoint U g.core)
    (a : Fringe D 2 (frontier U) r 0) (cf : ContinuousOn f strip) (inj : InjOn f strip)
    (path : f '' strip = U ∩ D.upper '' D.knot) (pos : f 4 = a.edge (label 0))
    (neg : f (-4) = a.edge (label 1)) : Nonempty (Bowl.Disk D h.v U r) := by
  obtain ⟨k,ck,ik,onto,draw⟩ := chord_paint room a cf inj path pos neg
  have border := (inside chord_web.compact ck ik).2
  rw [onto,border_eq] at border
  rw [← border] at a
  rw [← onto]
  refine Bowl.axes_disk (by norm_num) ck ik a {false} (fun _ => none) (injOn_singleton _ _) ?_
  intro p hp u
  have mem : p ∈ square := mem_closedBall_zero_iff.mpr hp
  have sub : k p ∈ U := onto.subset (mem_image_of_mem _ mem)
  have height (x) (hx : x ∈ D.knot) (e : D.upper x = k p) (t : ℝ) :
      D.press (h.v x) = Bowl.taper none |t| := by
    rw [h.off x hx (e.symm ▸ (disjoint_left.mp off sub))]
    apply Subtype.ext
    simp [Diagram.press,Diagram.squash,Bowl.taper,Bowl.crest]
  simp only [mem_singleton_iff,exists_eq_left]
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨p₁,p₂⟩ := Prod.mk.inj e
    obtain ⟨t,ht,eq⟩ := path.symm.subset ⟨sub,x,hx,p₁⟩
    exact ⟨t,ik (square_eq.symm.subset ⟨ht,by norm_num [strip,ray]⟩) mem ((draw t ht).trans eq),
      (height x hx p₁ t).symm.trans p₂⟩
  rintro ⟨t,rfl,rfl⟩
  have ht : t ∈ strip := (square_eq.subset mem).1
  have hit := (path.subset (mem_image_of_mem _ ht)).2
  rw [← draw t ht] at hit
  obtain ⟨x,hx,e⟩ := hit
  exact ⟨x,hx,Prod.ext e (height x hx e t)⟩

#print axioms Region.empty
#print axioms Region.chord

end Diao.Paint
end
