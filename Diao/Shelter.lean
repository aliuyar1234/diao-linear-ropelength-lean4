module

public import Diao.Contract

/-! Read the cut back with each protected crossing square strictly
inside the prescribed shore, including when the other child is a badge. -/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao.Material.Caps
open Surgery (Sphere)

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {A : Fin p.h → Set Sphere} {q : ℕ} {K : Set Sphere}

lemma buffered_block {c : D.crossings} {s : ℝ} (hs : s ∈ Ioo (3:ℝ) 4) : g.Buffered (g.block c s) := by
  intro i
  rcases eq_or_ne i c with rfl|n
  · left
    exact interior_maximal (image_mono ball_subset_closedBall) ((g.disk i).emb.isOpenMap _ isOpen_ball) |>.trans'
      (image_mono (closedBall_subset_ball hs.1))
  exact .inr ((g.separate n).mono (g.small (by norm_num)) (g.small hs.2.le))

namespace Route
variable (R : C.Route q) {r : ℝ}

def Clear (r : ℝ) := ∀ i : D.crossings, D.upper i ∈ p.U → ∀ b,
  D.upper i ∈ R.T.side b → D.upper i ∈ interior (R.E.beyond (2*r) b)

def Safe (r : ℝ) (s : C.Scan A) := ∀ i : D.crossings, D.upper i ∈ p.U → ∀ b,
  D.upper i ∈ R.T.side b → s.H '' g.block i 3 ⊆ interior p.U ∩ interior (R.E.beyond (2*r) b)

lemma eventually_clear : ∀ᶠ r in 𝓝 (0:ℝ), R.Clear r := by
  let _ : Finite D.crossings := D.finite_crossings.to_subtype
  have lim : Tendsto (fun x : ℝ => 2*x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_id).tendsto (0:ℝ) (f := fun x : ℝ => 2*x)
  unfold Clear
  refine eventually_all.mpr fun i => eventually_all.mpr fun _ => eventually_all.mpr fun b =>
    eventually_all.mpr fun m => lim.eventually (R.E.eventual_side m)

theorem shelter (cl : IsClosed K) (k : g.Buffered K) (sub : K ⊆ interior p.U)
    (safe : g.Buffered p.U) (collar : C.Collared) (a : C.Mask A) (h : R.Clear r) :
    ∃ s : C.Scan A, R.Safe r s ∧ s.H '' K = K := by
  let _ : Finite D.crossings := D.finite_crossings.to_subtype
  let B := ⋃ i : D.crossings, ⋃ (_ : D.upper i ∈ p.U), g.block i 3
  have closed : IsClosed B := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => g.closed i _
  have fit : B ⊆ interior p.U := iUnion_subset fun _ => iUnion_subset fun u => safe.inside u
  obtain ⟨s,fix⟩ := a.scan collar (cl.union closed) (union_subset sub fit)
  let V (i : D.crossings) := ⋂ b, ⋂ (_ : D.upper i ∈ R.T.side b), interior (R.E.beyond (2*r) b)
  obtain ⟨F,out,full,ink,sm⟩ := safe.contract k cl (V := V) (fun _ => isOpen_iInter_of_finite
    fun _ => isOpen_iInter_of_finite fun _ => isOpen_interior)
    (fun i m => mem_iInter₂.mpr (h i m))
  have holes (j) : (F.trans s.H) '' Paint.Radial.disk (C.k j) 1 = A j := by
    change s.H ∘ F '' _ = _
    rw [image_comp,(out.mono (subset_compl_iff_disjoint_right.mpr (C.misses j))).image_eq,image_id,s.holes]
  have lines (x) (m : x ∈ p.U) : (F.trans s.H) x ∈ C.shadow ↔ x ∈ D.upper '' D.knot := by
    have u := (Paint.stays (out.mono (compl_subset_compl.mpr interior_subset)) x).mpr m
    exact (s.reads _ u).trans (ink x)
  refine ⟨⟨F.trans s.H,holes,lines⟩,?_,?_⟩
  · intro i m b v
    change s.H ∘ F '' _ ⊆ _
    have inc : F '' g.block i 3 ⊆ K ∪ B := fun _ hx => .inr (mem_iUnion₂.mpr ⟨i,m,(sm i m hx).1⟩)
    rw [image_comp,(fix.mono inc).image_eq,image_id]
    exact fun _ w => ⟨safe.inside m (sm i m w).1,mem_iInter₂.mp (sm i m w).2 b v⟩
  change s.H ∘ F '' _ = _
  rw [image_comp,full,(fix.mono subset_union_left).image_eq,image_id]

#print axioms shelter

end Route
end Diao.Material.Caps
end
