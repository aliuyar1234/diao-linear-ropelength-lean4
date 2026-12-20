module

public import Diao.Coast

/-! Transport the old labels along radii. The orientation test is
made on the smaller circle, where the old tape is known. The same
open cylinder is then used at twice that radius for the new child. -/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao
open Surgery (Sphere)
open Plot (Phase Cylinder)

lemma parametrize {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {u : X → Sphere} {v : Y → Sphere} (a : IsEmbedding u) (b : IsEmbedding v)
    (eq : range u = range v) : ∃ e : X ≃ₜ Y, ∀ z, v (e z) = u z := by
  let d := a.toHomeomorph.trans (Homeomorph.setCongr eq)
  exact ⟨d.trans b.toHomeomorph.symm,fun z => congrArg Subtype.val (b.toHomeomorph.apply_symm_apply (d z))⟩

namespace Material.Caps.Route.Slice
open Paint.Radial (disk)
open Paint.Radial renaming point → beam

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} {R : C.Route q} {r : ℝ} (L : R.Slice r) (j : R.Whole)

lemma pull (S : Set Sphere) : L.s.H ⁻¹' S = L.s.H.symm '' S :=
  (L.s.H.symm.image_eq_preimage_symm _).symm

def iris (z : Cylinder) := L.s.H.symm (C.k j (Plot.Equator.polar z).val)

lemma iris_emb : IsOpenEmbedding (L.iris j) := L.s.H.symm.isOpenEmbedding.comp ((C.emb j).comp
  (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp Plot.Equator.polar.isOpenEmbedding))

lemma iris_eq (z : Cylinder) : L.iris j z = L.s.H.symm (beam (C.k j) (Real.exp z.1) z.2) := by
  rw [iris,Paint.Radial.shell]; rfl

lemma iris_level {t} (h : 0 < t) (z) :
    L.iris j z ∈ L.s.H ⁻¹' disk (C.k j) t ↔ z.1 ≤ Real.log t := by
  rw [iris,mem_preimage,L.s.H.apply_symm_apply,disk,(C.emb _).injective.mem_set_image,
    mem_closedBall_zero_iff,Plot.Equator.norm_polar,Real.le_log_iff_exp_le h]

lemma iris_edge {t} (h : 0 < t) : frontier (L.s.H ⁻¹' disk (C.k j) t) =
    range (fun y => L.iris j (Real.log t,y)) := by
  rw [← L.s.H.preimage_frontier,Paint.Radial.border (C.emb _) h,L.pull,← range_comp]
  congr 1; funext y; rw [L.iris_eq,Real.exp_log h]; rfl

lemma original (i) : L.s.H ⁻¹' L.A i = disk (C.k i) 1 := by rw [← L.s.holes,L.s.H.preimage_image]

lemma iris_angle : ∃ e : Label (p.n j) ≃ₜ Phase,
    ∀ z, L.iris j (Real.log (L.t j),e z) = (p.names j).edge z := by
  apply parametrize (p.names j).emb.isEmbedding ((L.iris_emb j).isEmbedding.comp (isEmbedding_prodMkRight _))
  change _ = range (fun y => L.iris j (Real.log (L.t j),y))
  rw [(p.names _).full,← L.iris_edge j (L.pos j),← L.round,L.original,C.border]

def dial (j : R.Whole) := (L.iris_angle j).choose
def roll (t : ℝ) (z : Label (p.n j)) := L.s.H.symm (beam (C.k j) t (L.dial j z))

lemma iris_roll {t} (h : 0 < t) (z) : L.iris j (Real.log t,L.dial j z) = L.roll j t z := by
  rw [L.iris_eq,Real.exp_log h]; rfl

lemma roll_old : L.roll j (L.t j) = (p.names j).edge :=
  funext fun _ => (L.iris_roll j (L.pos j) _).symm.trans ((L.iris_angle j).choose_spec _)

lemma light {t} (m : t ∈ Icc (L.t j) 1) (z) : beam (C.k j) t z ∈ visible L.A := by
  intro k
  obtain ⟨i,u⟩ := mem_iUnion.mp k
  have eq := Paint.Radial.radial ((L.pos j).le.trans m.1) z
  obtain rfl : i = j.val := by_contra fun n => disjoint_left.mp (C.apart n)
    (L.mask.small _ (interior_subset u)) ⟨_,mem_closedBall_zero_iff.mpr (eq.trans_le m.2),rfl⟩
  rw [L.round,Paint.Radial.inside (C.emb _) (L.pos j),beam,(C.emb _).injective.mem_set_image,
    mem_ball_zero_iff,eq] at u
  exact u.not_ge m.1

lemma passing {t} (m : t ∈ Icc (L.t j) 1) (z) :
    L.roll j t z ∈ D.upper '' D.knot ↔ z ∈ range label := by
  have rule (u) (h : u ∈ Icc (L.t j) 1) : L.roll j u z ∈ D.upper '' D.knot ↔ L.dial j z ∈ C.dots j :=
    (L.s.ink (L.light j h _)).trans (C.at_radius _ ⟨(L.pos j).trans_le h.1,h.2⟩ _)
  rw [rule t m,← rule (L.t j) ⟨le_rfl,by linarith [L.small j,L.pos j]⟩,L.roll_old,(p.names _).marks]

theorem small_channel (h : C.Guided) : Nonempty (Channel D (L.s.H ⁻¹' L.wide j) (L.roll j (2*L.t j))) := by
  let F := L.iris j
  let e := L.dial j
  let f := Bearing.plain F e
  have direct : Bearing.Direct f := by
    refine (h j).test (Bearing.plain_map (L.iris_emb j) e) (x := Real.log (L.t j)) (s := 0)
      continuous_id strictMono_id strictMono_id (Eventually.of_forall fun y => ?_)
    exact ⟨(L.iris_angle j).choose_spec _,Eventually.of_forall fun z => by
      rw [← L.original,L.round]; exact L.iris_level j (L.pos j) _⟩
  have v : 2*L.t j ∈ Icc (L.t j) 1 := ⟨by linarith [L.pos j],(L.small j).le⟩
  refine ⟨F,L.iris_emb j,Real.log (2*L.t j),(Paint.Radial.region (C.emb j) (L.doubled j)).pull _,
    L.iris_level j (L.doubled j),L.iris_edge j (L.doubled j),e,L.iris_roll j (L.doubled j),direct,
    L.passing j v,?_⟩
  have m : Real.exp (Real.log (2*L.t j)) ∈ Ioo (L.t j) 1 := by
    rw [Real.exp_log (L.doubled j)]; exact ⟨by linarith [L.pos j],L.small j⟩
  filter_upwards [Real.continuous_exp.continuousAt.eventually (isOpen_Ioo.eventually_mem m)] with x a z
  obtain ⟨y,rfl⟩ := e.surjective z
  change L.iris j (x,L.dial j y) ∈ _ ↔ L.iris j (Real.log (2*L.t j),L.dial j y) ∈ _
  rw [L.iris_roll j (L.doubled j),L.passing j v,L.iris_eq]
  exact L.passing j (Ioo_subset_Icc_self a) y

#print axioms small_channel

end Material.Caps.Route.Slice
end Diao
end
