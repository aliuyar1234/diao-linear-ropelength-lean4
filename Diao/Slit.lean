module

public import Diao.Inward

/-! In degree two a region cannot stop following the drawing at a
vertex: a slit with one free end does not locally separate the plane. -/

@[expose] public section

open Set Function Metric Topology

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)
open Diagram (Grid)

variable {U W L : Set Sphere} {x y z : Sphere}

private lemma slit {r : ℝ} (hr : 0 < r) (h : r ≤ 1) :
    IsPreconnected (ball (0:Grid) r \ range Edge.base) := by
  let p : Grid := (-r/2,0)
  have hp : p ∈ ball (0:Grid) r \ range Edge.base := by
    refine ⟨?_,?_⟩
    · simp only [p,mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,max_lt_iff,abs_lt]
      constructor <;> constructor <;> linarith
    rintro ⟨t,e⟩
    linarith [show t.val = -r/2 from congrArg Prod.fst e,t.property.1]
  suffices StarConvex ℝ p (ball 0 r \ range Edge.base) from (this.isPathConnected hp).isConnected.2
  rintro ⟨u,v⟩ ⟨m,n⟩ a b ha hb eq
  refine ⟨convex_ball _ _ hp.1 m ha hb eq,?_⟩
  rintro ⟨t,e⟩
  have d : t.val = a*(-r/2) + b*u := congrArg Prod.fst e
  have k : (0:ℝ) = a*0+b*v := congrArg Prod.snd e
  have pb : 0 < b := hb.lt_of_ne (by
    rintro rfl; simp only [add_zero] at eq; rw [eq] at d; linarith [t.property.1])
  have pos : 0 ≤ u := nonneg_of_mul_nonneg_right
    (by nlinarith [t.property.1] : 0 ≤ b*u) pb
  have le : u ≤ 1 := by
    simp only [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,max_lt_iff] at m
    exact (le_abs_self _).trans (m.1.le.trans h)
  exact n ⟨⟨u,pos,le⟩,Prod.ext rfl (by change (0:ℝ) = v; nlinarith)⟩

lemma Edge.slit (a : Edge x y L) (m : W ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ W ∧ IsPreconnected (V \ L) := by
  obtain ⟨f,emb,rfl,_,rfl⟩ := a.chart
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp (emb.continuous.continuousAt.preimage_mem_nhds m)
  let s := min r 1
  have pos : 0 < s := lt_min hr one_pos
  have c := (Plot.slit pos (min_le_right _ _)).image f emb.continuous.continuousOn
  rw [image_sdiff emb.injective,← range_comp] at c
  exact ⟨_,emb.isOpenMap.image_mem_nhds (ball_mem_nhds _ pos),
    image_subset_iff.mpr ((ball_subset_ball (min_le_left _ _)).trans b),c⟩

namespace Strings
variable {I : Type} (S : Strings I) {i : I} {u : Bool × I}

lemma pinned (m : z ∈ S.X) : z ∈ S.net.ink := S.net.vertex ⟨_,m⟩

lemma rod (i) : S.L i ⊆ S.net.ink := by
  obtain ⟨a,b⟩ := S.has i (x := ⟨_,S.start i⟩) (y := ⟨_,S.stop i⟩) rfl rfl
  exact b ▸ S.net.sub a

lemma on_rod (u) : S.foot u ∈ S.L u.2 := by
  unfold foot; split
  · exact (S.arcs _).ends_mem.2
  exact (S.arcs _).ends_mem.1

lemma endpoint (m : z ∈ S.X) (n : z ∈ S.L i) : ∃ u ∈ S.atPoint z, u.2 = i := by
  rcases S.pins i _ m n with rfl|rfl
  · exact ⟨(false,i),rfl,rfl⟩
  exact ⟨(true,i),rfl,rfl⟩

lemma direct (h : u ∈ S.atPoint z) : ∃ w, Edge z w (S.L u.2) := by
  rw [← show S.foot u = z from h]
  unfold foot; split
  · exact ⟨_,(S.arcs _).rev⟩
  exact ⟨_,S.arcs _⟩

lemma near_node (m : z ∈ S.X) : ∀ᶠ w in 𝓝 z, w ≠ z → w ∈ S.net.ink →
    ∃ u ∈ S.atPoint z, w ∈ S.middle u.2 := by
  let _ := S.fin.to_subtype
  let v : S.X := ⟨z,m⟩
  filter_upwards [show ∀ᶠ w in 𝓝 z, w ≠ S.net.p v → w ∈ S.net.ink →
      ∃ y, S.net.g.Adj v y ∧ w ∈ S.net.interiorEdge v y from S.net.close_to v] with w hw
  intro ne h
  obtain ⟨b,e,f⟩ := hw ne h
  obtain ⟨i,eq⟩ := S.line (S.net.g.mem_edgeSet.mpr e)
  obtain ⟨u,o,k⟩ := S.endpoint m (eq.subset (S.net.ends e).1)
  refine ⟨u,o,?_⟩
  rw [k]
  have out : w ∉ S.X := fun t => S.net.clean e f ⟨⟨w,t⟩,rfl⟩
  exact ⟨eq.subset f.1,fun h => h.elim (fun b => out (b.symm ▸ S.start i))
    (fun b => out (b.symm ▸ S.stop i))⟩

lemma touch (h : Region S.net.ink U) (m : z ∈ S.middle i) (k : z ∈ closure U) :
    S.L i ⊆ frontier U := by
  let _ := S.fin.to_subtype
  obtain ⟨a,b⟩ := S.has i (x := ⟨_,S.start i⟩) (y := ⟨_,S.stop i⟩) rfl rfl
  refine ((S.arcs i).touches (S.rod i) ?_ h m k).2
  have c := S.net.closed_off a
  rw [Net.interiorEdge,b] at c; exact c

theorem follows [Finite I] (h : Region S.net.ink U) (pin : z ∈ S.X) (k : z ∈ frontier U)
    (d : (S.atPoint z).ncard ≤ 2) (m : z ∈ S.L i) : S.L i ⊆ frontier U := by
  obtain ⟨u,hu,rfl⟩ := S.endpoint pin m
  by_contra bad
  have few : (S.atPoint z \ {u}).ncard ≤ 1 := by rw [ncard_sdiff_singleton_of_mem hu]; omega
  have localize : ∀ᶠ w in 𝓝 z, w ≠ z → w ∈ frontier U →
      ∃ v ∈ S.atPoint z \ {u}, w ∈ S.L v.2 := by
    filter_upwards [S.near_node pin] with w sw
    intro ne hit
    obtain ⟨v,p,mv⟩ := sw ne (h.surround hit)
    exact ⟨v,⟨p,by rintro rfl; exact bad (S.touch h mv hit.1)⟩,mv.1⟩
  have forbid (T : Set Sphere) (sub : T ⊆ S.net.ink) (off : S.middle u.2 ⊆ Tᶜ)
      (test : ∀ w ∈ frontier U, w ∈ T ∨ (w ≠ z ∧ ¬ ∃ v ∈ S.atPoint z \ {u}, w ∈ S.L v.2))
      (room : ∀ W ∈ 𝓝 z, ∃ V ∈ 𝓝 z, V ⊆ W ∧ IsPreconnected (V \ T)) : False := by
    obtain ⟨V,v,subV,con⟩ := room _ localize
    obtain ⟨w,wv,wu⟩ := mem_closure_iff_nhds.mp k.1 _ v
    have incl : V \ T ⊆ U := capture h.op con (fun y t e => by
      obtain ⟨n,o⟩ := (test y e).resolve_left t.2
      exact o (subV t.1 n e)) ⟨_,⟨wv,fun a => h.off wu (sub a)⟩,wu⟩
    obtain ⟨y,yv,ym⟩ := mem_closure_iff_nhds.mp ((S.arcs _).middle.2 m) _ v
    exact h.off (incl ⟨yv,off ym⟩) (S.rod _ ym.1)
  by_cases other : (S.atPoint z \ {u}).Nonempty
  · obtain ⟨v,hv⟩ := other
    obtain ⟨y,e⟩ := S.direct hv.1
    refine forbid _ (S.rod v.2) ?_ ?_ (fun _ => e.slit)
    · intro t mt l
      have b := S.apart _ _ _ mt.1 l (S.off _ mt)
      apply hv.2
      obtain ⟨a,i⟩ := u; obtain ⟨b',j⟩ := v
      change i = j at b; subst j
      have eq := (show S.foot (a,i) = z from hu).trans (show S.foot (b',i) = z from hv.1).symm
      cases a <;> cases b' <;> first | rfl | exact (S.ne i eq).elim | exact (S.ne i eq.symm).elim
    intro w _
    refine or_iff_not_imp_left.mpr fun n => ⟨by rintro rfl; exact n e.ends_mem.1,?_⟩
    rintro ⟨j,hj,a⟩
    exact n (((ncard_le_one_iff (toFinite _)).mp few hj hv) ▸ a)
  refine forbid {z} (singleton_subset_iff.mpr (S.pinned pin)) (fun _ w e =>
    S.off _ w (e.symm ▸ pin)) (fun _ _ => or_iff_not_imp_left.mpr fun n =>
      ⟨n,fun ⟨v,a,_⟩ => other ⟨v,a⟩⟩) ?_
  intro _ w
  obtain ⟨V,v,s,c⟩ := puncture w
  exact ⟨V,v,s,c.2⟩

#print axioms follows

end Strings
end Diao.Plot
end
