module

public import Diao.FinalContact

/-! The marked annulus as a compact parametrized network. -/

@[expose] public section

open Set Function Topology Metric

noncomputable section
namespace Diao.Paint.Radial.Contacts
open Plot (Phase DialSquare)
open Surgery (Sphere)
open Division (band one two)

variable {k : ℂ → Sphere} {R : ℝ} {A : Set Sphere} {Z : Set Phase} (c : Contacts k R A Z)

def rise (z) (s : ℝ) := c.t z + (s-1)*(R-c.t z)

lemma start (z) : c.rise z 1 = c.t z := by simp [rise]
lemma endAt (z) : c.rise z 2 = R := by unfold rise; ring
lemma inc (z) : StrictMono (c.rise z) := fun _ _ a => add_lt_add_right
  (mul_lt_mul_of_pos_right (sub_lt_sub_right a _) (sub_pos.mpr (c.good z).2)) _

lemma along (z) : c.rise z '' band = Icc (c.t z) R := by
  rw [ContinuousOn.image_Icc_of_monotoneOn (by norm_num) (by unfold rise; fun_prop)
    ((c.inc z).monotone.monotoneOn _),c.start,c.endAt]

lemma positive (z) {s} (h : s ∈ band) : 0 < c.rise z s :=
  (c.good z).1.trans_le ((c.along z).subset (mem_image_of_mem _ h)).1

def loops (Z : Set Phase) := {p : ℝ × Phase | p.1 ∈ band ∧ (p.1 = 1 ∨ p.1 = 2 ∨ p.2 ∈ Z)}

def route (p : ℝ × Phase) := if p.1 = 1 then c.f p.2 else point k (c.rise p.2 p.1) p.2

lemma inner (z) : c.route (1,z) = c.f z := by simp [route]
lemma outer (z) : c.route (2,z) = point k R z := by norm_num [route,c.endAt]
lemma spoke {z} (m : z ∈ Z) (s) : c.route (s,z) = point k (c.rise z s) z := by
  by_cases h : s = 1
  · rw [h,c.inner,c.start,c.align z m]
  exact ite_eq_right h

private lemma split : loops Z = ({1} ×ˢ univ ∪ {2} ×ˢ univ) ∪ band ×ˢ Z := by
  ext ⟨s,z⟩
  simp only [loops,mem_ofPred_eq,mem_union,mem_prod,mem_singleton_iff,mem_univ,and_true]
  have := one
  have := two
  grind

lemma compact (fin : Z.Finite) : IsCompact (loops Z) := by
  rw [split]; exact ((isCompact_singleton.prod isCompact_univ).union
    (isCompact_singleton.prod isCompact_univ)).union (isCompact_Icc.prod fin.isCompact)

lemma continuous (emb : IsOpenEmbedding k) (fin : Z.Finite) : ContinuousOn c.route (loops Z) := by
  have ck := emb.continuous
  have left : ContinuousOn c.route ({1} ×ˢ univ) := by
    refine (c.emb.continuous.comp continuous_snd).continuousOn.congr ?_
    rintro ⟨s,z⟩ ⟨h,_⟩; rw [show s = 1 from h]; exact c.inner z
  have right : ContinuousOn c.route ({2} ×ˢ univ) := by
    have f : Continuous (fun p : ℝ × Phase => point k R p.2) := by unfold point; fun_prop
    refine f.continuousOn.congr ?_
    rintro ⟨s,z⟩ ⟨h,_⟩; rw [show s = 2 from h]; exact c.outer z
  have sides : ContinuousOn c.route (band ×ˢ Z) := by
    have t : ContinuousOn (fun p : ℝ × Phase => c.t p.2) (band ×ˢ Z) :=
      (fin.continuousOn c.t).comp continuous_snd.continuousOn fun _ m => m.2
    have f : ContinuousOn (fun p : ℝ × Phase => point k (c.rise p.2 p.1) p.2) (band ×ˢ Z) := by
      unfold point rise; fun_prop
    exact f.congr (fun _ h => c.spoke h.2 _)
  rw [split]
  have h (x : ℝ) : IsClosed ({x} ×ˢ (univ : Set Phase)) := isClosed_singleton.prod isClosed_univ
  exact (left.union_of_isClosed right (h _) (h _)).union_of_isClosed sides ((h _).union (h _))
    (isClosed_Icc.prod fin.isClosed)

lemma into (d : Aperture k R A) : MapsTo c.route (loops Z) (disk k R) := by
  rintro ⟨s,z⟩ ⟨h,_⟩
  by_cases e : s = 1
  · subst s; rw [c.inner]; exact image_mono ball_subset_closedBall
      (d.small (d.closed.frontier_subset (c.full.subset (mem_range_self z))))
  rw [route,ite_eq_right (show (s,z).1 ≠ 1 from e)]
  refine ⟨_,mem_closedBall_zero_iff.mpr ?_,rfl⟩
  exact (radial (c.positive z h).le z).trans_le ((c.along z).subset (mem_image_of_mem _ h)).2

lemma injective (emb : IsOpenEmbedding k) (cl : IsClosed A) : InjOn c.route (loops Z) := by
  have inside (s z) (h : s ∈ band) : c.route (s,z) ∈ A ↔ s = 1 := by
    by_cases e : s = 1
    · subst s; rw [c.inner]; exact iff_of_true (cl.frontier_subset (c.full.subset (mem_range_self z))) rfl
    rw [route,ite_eq_right (show (s,z).1 ≠ 1 from e)]
    exact iff_of_false (c.after z _ ((c.start z).symm.trans_lt (c.inc z (h.1.lt_of_ne (Ne.symm e))))) e
  rintro ⟨s,z⟩ ⟨m,_⟩ ⟨t,y⟩ ⟨n,_⟩ e
  have same : s = 1 ↔ t = 1 := (inside s z m).symm.trans (by rw [e,inside t y n])
  by_cases h : s = 1
  · rw [same.mp h,h,c.inner,c.inner] at e
    rw [h,same.mp h,c.emb.injective e]
  simp only [route,ite_eq_right h,ite_eq_right (mt same.mpr h)] at e
  obtain ⟨u,rfl⟩ := eq emb (c.positive z m) (c.positive y n) e
  exact Prod.ext ((c.inc z).injective u) rfl

#print axioms continuous
#print axioms injective

end Diao.Paint.Radial.Contacts
end
