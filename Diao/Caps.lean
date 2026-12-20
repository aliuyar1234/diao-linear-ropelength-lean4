module

public import Diao.Valence

/-! Replace the ignored drawing in each window by a star, including
the centre of an empty window as an isolated vertex. -/

@[expose] public section

open Set Function Metric Topology

noncomputable section
namespace Diao
open Surgery (Sphere)

theorem Plot.radius {k : ℂ → Sphere} (h : IsOpenEmbedding k) {w : ℂ} (m : ‖w‖ = 1) :
    Plot.Edge (k 0) (k w) (range fun t : unitInterval => k (t.val • w)) := by
  have ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [m]; norm_num)
  let line (t : ℝ) := k (t • w)
  have i : Injective line := h.injective.comp (smul_left_injective ℝ ne)
  have c : Continuous line := h.continuous.comp (continuous_id.smul continuous_const)
  let a : Path (k 0) (k w) := ⟨⟨fun t => line t,c.comp continuous_subtypeVal⟩,
    by simp [line],by simp [line]⟩
  let b : Path (k 0) (line (-1)) := ⟨⟨fun t => line (-t.val),c.comp (by fun_prop)⟩,
    by simp [line],by simp⟩
  let d : Path (k w) (line 2) := ⟨⟨fun t => line (1+t.val),c.comp (by fun_prop)⟩,
    by simp [line],by norm_num⟩
  refine Plot.completion a (i.comp Subtype.val_injective) (Plot.approach b ?_ ?_)
    (Plot.approach d ?_ ?_)
  · exact fun _ _ e => Subtype.ext (neg_injective (i e))
  · rintro t ht ⟨s,e⟩
    have eq : s.val = -t.val := i e
    linarith [s.property.1,show (0:ℝ) < t.val from ht.1]
  · exact fun _ _ e => Subtype.ext (add_left_cancel (i e))
  rintro t ht ⟨s,e⟩
  have eq : s.val = 1+t.val := i e
  linarith [s.property.2,show (0:ℝ) < t.val from ht.1]

namespace Material
variable {D : Diagram} {g : D.Guard} {p : Material g}

structure Caps (p : Material g) where
  k : Fin p.h → ℂ → Sphere
  emb : ∀ i, IsOpenEmbedding (k i)
  rim : ∀ i, k i '' sphere 0 1 = p.rim i
  sep : Pairwise (fun i j => Disjoint (k i '' ball 0 1) (k j '' ball 0 1))
  outside : (⋃ i, k i '' ball 0 1) = p.Uᶜ

namespace Caps

def initial (g : D.Guard) : Caps (start g) where
  k := Fin.elim0
  emb i := Fin.elim0 i
  rim i := Fin.elim0 i
  sep := fun i => Fin.elim0 i
  outside := by simp [start]

variable (C : Caps p)

def pole (j) := C.k j 0

lemma out (j) : C.k j '' ball 0 1 ⊆ p.Uᶜ := fun _ h => C.outside.subset (mem_iUnion.mpr ⟨j,h⟩)

lemma centre (j) : C.pole j ∈ C.k j '' ball 0 1 := ⟨0,mem_ball_self one_pos,rfl⟩

lemma pole_out (j) : C.pole j ∉ p.U := C.out j (C.centre j)

lemma pole_inj : Injective C.pole := by
  intro i j e
  exact by_contra fun ne => disjoint_left.mp (C.sep ne) (C.centre i) (e.symm ▸ C.centre j)

def post (p : Material g) (i : Fin p.size.ends) := (p.stitch i).1

lemma mark_at (i) : p.mark i ∈ p.rim (post p i) :=
  (p.names _).full.subset (mem_range_self _)

lemma mark_in (i) : p.mark i ∈ p.U := p.closed.frontier_subset
  (p.mark_iff.mp (mem_range_self i)).1

def aim (i) := invFun (C.k (post p i)) (p.mark i)

lemma target (i) : C.k (post p i) (C.aim i) = p.mark i ∧ ‖C.aim i‖ = 1 := by
  obtain ⟨w,hw,e⟩ := (C.rim _).symm.subset (mark_at i)
  have d : C.aim i = w := by unfold aim; rw [← e]; exact leftInverse_invFun (C.emb _).injective _
  rw [d]; exact ⟨e,mem_sphere_zero_iff_norm.mp hw⟩

def ray (i) (t : unitInterval) := C.k (post p i) (t.val • C.aim i)

lemma zero (i) : C.ray i 0 = C.pole (post p i) := by simp [ray,pole]

lemma one (i) : C.ray i 1 = p.mark i := by simpa [ray] using (C.target i).1

lemma edge (i) : Plot.Edge (C.pole (post p i)) (p.mark i) (range (C.ray i)) := by
  have h := Plot.radius (C.emb (post p i)) (C.target i).2
  rw [(C.target i).1] at h
  exact h

lemma radial (i) (t : unitInterval) : ‖t.val • C.aim i‖ = t.val := by
  rw [norm_smul,(C.target i).2,mul_one,Real.norm_eq_abs,abs_of_nonneg t.property.1]

lemma tip {i t} (ne : t ≠ 1) : C.ray i t ∈ C.k (post p i) '' ball 0 1 := by
  refine ⟨_,mem_ball_zero_iff.mpr ?_,rfl⟩
  rw [C.radial]
  exact lt_of_le_of_ne t.property.2 (fun e => ne (Subtype.ext e))

lemma inner {i z} (m : z ∈ range (C.ray i)) (u : z ∈ p.U) : z = p.mark i := by
  obtain ⟨t,rfl⟩ := m
  rw [show t = 1 from by_contra fun a => C.out _ (C.tip a) u,C.one]

lemma distinct {i j s t} (e : C.ray i s = C.ray j t) (ns : s ≠ 0) : i = j := by
  by_cases hs : s = 1
  · rw [hs,C.one] at e
    exact p.mark_inj (C.inner ⟨_,e.symm⟩ (mark_in i))
  have ht : t ≠ 1 := by rintro rfl; rw [C.one] at e; exact C.out _ (C.tip hs) (e.symm ▸ mark_in j)
  have same : post p i = post p j := by_contra fun ne =>
    disjoint_left.mp (C.sep ne) (C.tip hs) (e.symm ▸ C.tip ht)
  unfold ray at e
  rw [same] at e
  have d := (C.emb _).injective e
  have eq : s.val = t.val := (C.radial i s).symm.trans ((congrArg norm d).trans (C.radial j t))
  rw [← eq] at d
  have w : C.aim i = C.aim j := smul_right_injective ℂ (show s.val ≠ 0 from
    fun z => ns (Subtype.ext z)) d
  apply p.mark_inj; rw [← (C.target i).1,← (C.target j).1,same,w]

lemma from_pole {j i} (m : C.pole j ∈ range (C.ray i)) : j = post p i := by
  obtain ⟨t,e⟩ := m
  have ht : t ≠ 1 := by rintro rfl; rw [C.one] at e; exact C.pole_out j (e ▸ mark_in i)
  exact by_contra fun ne => disjoint_left.mp (C.sep ne) (C.centre j) (e ▸ C.tip ht)

#print axioms edge
#print axioms distinct

end Caps
end Material
end Diao
end
