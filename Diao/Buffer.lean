module

public import Diao.Parallel

/-! A strict reserve around the core. This is needed even for a cut
of a disk left by an earlier concentric cut. -/

@[expose] public section

open Function Set Topology Metric Filter
open scoped Pointwise

noncomputable section
namespace Diao
open Surgery (Sphere)
open Diagram (Grid)

lemma widen {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {f : X → Sphere} (cf : Continuous f) {s : ℝ} (pos : 0 < s) {U : Set Sphere}
    (op : IsOpen U) (sub : f '' closedBall 0 s ⊆ U) :
    ∀ᶠ r in 𝓝 s, f '' closedBall 0 r ⊆ U := by
  have ev : ∀ᶠ r in 𝓝 s, ∀ z ∈ closedBall (0:X) 1, f (r • z) ∈ U := by
    refine Plot.uniform (isCompact_closedBall _ _) fun z hz => ?_
    have h : f (s • z) ∈ U := sub ⟨_,by rw [← smul_unitClosedBall_of_nonneg pos.le]; exact ⟨_,hz,rfl⟩,rfl⟩
    exact (cf.comp (continuous_fst.smul continuous_snd)).continuousAt.eventually (op.eventually_mem h)
  filter_upwards [eventually_gt_nhds pos,ev] with r hr h
  rw [← smul_unitClosedBall_of_nonneg hr.le]
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩; exact h z hz

variable {D : Diagram}

namespace Diagram.Guard
variable (g : D.Guard)

def block (c : D.crossings) (s : ℝ) := (g.disk c).land '' closedBall 0 s

lemma middle (c : D.crossings) {s : ℝ} (h : 0 ≤ s) : D.upper c ∈ g.block c s :=
  ⟨0,mem_closedBall_self h,(g.disk c).origin⟩

lemma small {c : D.crossings} {s : ℝ} (h : s ≤ 4) : g.block c s ⊆ (g.disk c).square :=
  image_mono (closedBall_subset_closedBall h)

lemma unique {c i : D.crossings} {s : ℝ} (h : s ≤ 4) (m : D.upper i ∈ g.block c s) : i = c :=
  by_contra fun n => disjoint_left.mp (g.separate n) (g.middle i (show 0 ≤ (4:ℝ) by norm_num)) (g.small h m)

def Buffered (U : Set Sphere) := ∀ c, g.block c 3 ⊆ interior U ∨ Disjoint (g.block c 3) U

lemma Buffered.inside {g : D.Guard} {U} (h : g.Buffered U) {c : D.crossings} (a : D.upper c ∈ U) :
    g.block c 3 ⊆ interior U := (h c).resolve_right (fun d =>
  disjoint_left.mp d (g.middle c (by norm_num)) a)

lemma Buffered.larger {g : D.Guard} {U} (h : g.Buffered U) {c : D.crossings} (a : D.upper c ∈ U) :
    ∃ s ∈ Ioo (3:ℝ) 4, g.block c s ⊆ interior U := by
  have e := widen (g.disk c).emb.continuous (by norm_num) isOpen_interior (h.inside a)
  obtain ⟨s,hs,l,m⟩ := (eventually_mem_nhdsWithin (s := Ioi (3:ℝ)) |>.and
    (eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds (by norm_num : (3:ℝ) < 4)).and e))).exists
  exact ⟨s,⟨hs,l⟩,m⟩

lemma Buffered.clear {g : D.Guard} {U} (h : g.Buffered U) (cl : IsClosed U) :
    Disjoint g.core (frontier U) := by
  rw [disjoint_left]
  intro x hx f
  obtain ⟨i,k⟩ := mem_iUnion.mp hx
  have v := image_mono ball_subset_closedBall k
  exact (h i).elim (fun m => f.2 (m v)) (fun d => disjoint_left.mp d v (cl.frontier_subset f))

end Diagram.Guard

namespace Material.Caps
variable {g : D.Guard} {p : Material g} (C : Caps p)

lemma shadow_in {x} (m : x ∈ p.U) : x ∈ C.shadow ↔ x ∈ D.upper '' D.knot := by
  refine ⟨fun h => ?_,fun h => .inl ⟨m,h⟩⟩
  rcases h with h|h
  · exact h.2
  obtain ⟨i,u⟩ := mem_iUnion.mp h
  rw [C.inner u m]; exact (p.mark_iff.mp (mem_range_self i)).2

lemma closed_shadow : IsClosed C.shadow := by
  exact (p.closed.inter (D.compact.image D.continuous_upper).isClosed).union
    (isClosed_iUnion_of_finite fun i => (C.edge i).closed)

lemma near_pole (j) : ∀ᶠ z in 𝓝 (C.pole j), z ≠ C.pole j →
    (z ∈ C.shadow ↔ ∃ i, post p i = j ∧ z ∈ C.spoke i) := by
  filter_upwards [((C.emb j).isOpenMap _ isOpen_ball).mem_nhds (C.centre j)] with z m n
  refine ⟨fun h => ?_,fun ⟨i,_,u⟩ => .inr (mem_iUnion.mpr ⟨i,u.1⟩)⟩
  have a := C.out j m
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp (h.resolve_left fun h => a h.1)
  have r : post p i = j := by_contra fun ne => disjoint_left.mp (C.sep ne)
    (C.tip (by rintro rfl; rw [C.one] at a; exact a (mark_in i))) m
  refine ⟨i,r,mem_range_self _,?_⟩
  rw [r]; exact fun k => k.elim n (fun e => a (e.symm ▸ mark_in i))

#print axioms near_pole

end Material.Caps
end Diao
end
