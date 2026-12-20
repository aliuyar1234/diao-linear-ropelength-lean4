module

public import Diao.SlotCut

/-! Split windows are rectangles in the middle of the strip. Each
unsplit window receives two concentric circles beyond the strip and
its collars, the smaller one for the parent and the larger for a child. -/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao.Material.Caps.Route
open Surgery (Sphere)
open Paint.Radial (Aperture Single disk)

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p} {q : ℕ} (R : C.Route q)

def side (j : R.Whole) : Bool := by
  classical
  exact if C.pole j ∈ R.T.side true then true else false

lemma ashore (j : R.Whole) : C.pole j ∈ R.T.side (R.side j) := by
  unfold side; split
  · assumption
  exact (R.T.all j.property).resolve_right (by assumption)

structure Slice (R : C.Route q) (r : ℝ) where
  d : ℝ
  slim : R.data.Slim d r
  lines : R.data.Exact r R.E.line C.shadow
  A : Fin p.h → Set Sphere
  mask : C.Mask A
  split : ∀ j : R.Fork, A j = R.slot d r j
  t : R.Whole → ℝ
  pos : ∀ j, 0 < t j
  small : ∀ j, 2*t j < 1
  round : ∀ j : R.Whole, A j = disk (C.k j) (t j)
  away : ∀ j : R.Whole, disk (C.k j) (2*t j) ⊆ interior (R.E.beyond (3*r) (R.side j))
  s : C.Scan A
  safe : R.Safe r s

theorem slice (buffer : g.Buffered p.U) (collar : C.Collared) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ K, IsClosed K → g.Buffered K → K ⊆ interior p.U →
    ∃ L : R.Slice r, L.s.H '' K = K := by
  classical
  obtain ⟨d,_,ev⟩ := R.local_data.thin R.near
  have at_whole : ∀ᶠ r in 𝓝 (0:ℝ), ∀ j : R.Whole, C.pole j ∈ interior (R.E.beyond (3*r) (R.side j)) := by
    have lim : Tendsto (fun x : ℝ => 3*x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const.mul continuous_id).tendsto (0:ℝ) (f := fun x : ℝ => 3*x)
    exact eventually_all.mpr fun j => lim.eventually (R.E.eventual_side (R.ashore j))
  filter_upwards [ev,eventually_nhdsWithin_of_eventually_nhds (R.eventually_clear.and at_whole)] with
    r ⟨slim,lines,m⟩ ⟨clear,far⟩ K cl k sub
  have each (j : R.Whole) : ∃ t > (0:ℝ), 2*t < 1 ∧ disk (C.k j) (2*t) ⊆
      interior (R.E.beyond (3*r) (R.side j)) := by
    obtain ⟨u,pos,fit⟩ := nhds_basis_closedBall.mem_iff.mp ((C.emb j).continuous.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (show C.k j 0 ∈ _ from far j)))
    exact ⟨min 1 u / 4,by positivity,by linarith [min_le_left (1:ℝ) u],image_subset_iff.mpr
      ((closedBall_subset_closedBall (by linarith [min_le_right (1:ℝ) u])).trans fit)⟩
  choose t pos small away using each
  let A (j) := if h : C.pole j ∈ R.T.J then R.slot d r ⟨j,h⟩ else disk (C.k j) (t ⟨j,h⟩)
  have split (j : R.Fork) : A j = R.slot d r j := dite_eq_left j.property
  have round (j : R.Whole) : A j = disk (C.k j) (t j) := dite_eq_right j.property
  have spec (j) : Aperture (C.k j) 1 (A j) ∧ ∀ z ∈ C.dots j, Single (C.k j) (A j) z := by
    unfold A; split
    · rename_i h; exact slot_fit slim (m ⟨j,h⟩)
    rename_i n
    let l : R.Whole := ⟨j,n⟩
    exact ⟨.round (C.emb j) (pos l) (by linarith [pos l,small l]),
      fun z _ => Aperture.single (C.emb _) (pos l) z⟩
  have mask : C.Mask A := ⟨fun j => (spec j).1,fun j => (spec j).2⟩
  obtain ⟨s,safe,fix⟩ := R.shelter cl k sub buffer collar mask clear
  exact ⟨⟨d,slim,lines,A,mask,split,t,pos,small,round,away,s,safe⟩,fix⟩

#print axioms slice

end Diao.Material.Caps.Route
end
