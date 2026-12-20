module

public import Diao.Bowl
public import Diao.Templates

/-!
Local secants for a finite union of four-segment paths. A common start
is allowed for two paths. A compactness argument at the *entire* fibre
rules out additional nearby branches, including at a resolved crossing.
-/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao.Bowl

def LinearStep (f : ℝ → Space) (a b : ℝ) :=
  ∃ v, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f t = f s + (t-s) • v

structure Broken (f : ℝ → Space) : Prop where
  one : LinearStep f 0 1
  two : LinearStep f 1 2
  three : LinearStep f 2 3
  four : LinearStep f 3 4

variable {f : ℝ → Space} {a b : ℝ} {s : Radius}

private theorem unit_leg (x u : Space) : ∃ v, ‖v‖ = 1 ∧ leg x u ⊆ leg x v := by
  rcases eq_or_ne u 0 with rfl|ne
  · refine ⟨ex,unit_ex,?_⟩
    rintro _ ⟨t,_,rfl⟩; exact ⟨0,le_rfl,by simp⟩
  have hn := norm_pos_iff.mpr ne
  refine ⟨‖u‖⁻¹ • u,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_cancel₀ hn.ne'],?_⟩
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨t*‖u‖,mul_nonneg ht hn.le,?_⟩
  dsimp only; rw [smul_smul,mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]

private theorem pair (x u v : Space) : ∃ w z, ‖w‖ = 1 ∧ ‖z‖ = 1 ∧ w ≠ z ∧
    leg x u ∪ leg x v ⊆ leg x w ∪ leg x z := by
  obtain ⟨w,hw,l⟩ := unit_leg x u
  obtain ⟨z,hz,r⟩ := unit_leg x v
  rcases eq_or_ne w z with rfl|ne
  · refine ⟨w,-w,hw,by rw [norm_neg,hw],?_,(union_subset l r).trans subset_union_left⟩
    intro e
    have zero : w = 0 := by
      ext i
      have eq : w i = -w i := congrArg (· i) e
      change w i = 0; linarith
    simp [zero] at hw
  exact ⟨w,z,hw,hz,ne,union_subset_union l r⟩

private def Back (f : ℝ → Space) (s : Radius) :=
  ∃ v, ∀ᶠ t : Radius in 𝓝 s, t ≤ s → f t ∈ leg (f s) v

private def Ahead (f : ℝ → Space) (s : Radius) :=
  ∃ v, ∀ᶠ t : Radius in 𝓝 s, s ≤ t → f t ∈ leg (f s) v

private lemma back (h : LinearStep f a b) (l : a < s) (r : (s:ℝ) ≤ b) : Back f s := by
  obtain ⟨v,step⟩ := h
  refine ⟨-v,?_⟩
  filter_upwards [continuous_subtypeVal.continuousAt.eventually (lt_mem_nhds l)] with t ht le
  have k : (t:ℝ) ≤ s := le
  refine ⟨s.val-t.val,sub_nonneg.mpr k,?_⟩
  dsimp only; rw [smul_neg,← neg_smul,neg_sub]
  exact (step s ⟨l.le,r⟩ t ⟨le_of_lt ht,k.trans r⟩).symm

private lemma ahead (h : LinearStep f a b) (l : a ≤ s) (r : (s:ℝ) < b) : Ahead f s := by
  obtain ⟨v,step⟩ := h
  refine ⟨v,?_⟩
  filter_upwards [continuous_subtypeVal.continuousAt.eventually (gt_mem_nhds r)] with t ht le
  have k : (s:ℝ) ≤ t := le
  exact ⟨t.val-s.val,sub_nonneg.mpr k,(step s ⟨l,r.le⟩ t ⟨l.trans k,le_of_lt ht⟩).symm⟩

private theorem Broken.positive (h : Broken f) (p : 0 < (s:ℝ)) :
    ∃ u v, ∀ᶠ t : Radius in 𝓝 s, f t ∈ leg (f s) u ∪ leg (f s) v := by
  have left : Back f s := by
    rcases le_or_gt (s:ℝ) 1 with l|l
    · exact back h.one p l
    rcases le_or_gt (s:ℝ) 2 with k|k
    · exact back h.two l k
    rcases le_or_gt (s:ℝ) 3 with r|r
    · exact back h.three k r
    exact back h.four r s.property.2
  have right : Ahead f s := by
    rcases lt_or_ge (s:ℝ) 1 with l|l
    · exact ahead h.one p.le l
    rcases lt_or_ge (s:ℝ) 2 with k|k
    · exact ahead h.two l k
    rcases lt_or_ge (s:ℝ) 3 with r|r
    · exact ahead h.three k r
    rcases s.property.2.eq_or_lt with e|e
    · refine ⟨0,Eventually.of_forall fun t ht => ?_⟩
      obtain rfl : t = s := le_antisymm (t.property.2.trans_eq e.symm) ht
      exact ⟨0,le_rfl,by simp⟩
    exact ahead h.four r e
  obtain ⟨u,hu⟩ := left
  obtain ⟨v,hv⟩ := right
  refine ⟨u,v,?_⟩
  filter_upwards [hu,hv] with t a b
  exact (le_total t s).imp a b

private theorem Broken.start (h : Broken f) (p : (s:ℝ) = 0) :
    ∃ u, ∀ᶠ t : Radius in 𝓝 s, f t ∈ leg (f s) u := by
  obtain ⟨u,e⟩ := ahead (s := s) h.one p.ge (by rw [p]; norm_num)
  exact ⟨u,e.mono fun t ht => ht (p.trans_le t.property.1)⟩

variable {ι : Type} [Finite ι] (g : ι → ℝ → Space)

def unionPaths := ⋃ i, range fun t : Radius => g i t

theorem compact_paths (cont : ∀ i, Continuous fun t : Radius => g i t) : IsCompact (unionPaths g) :=
  isCompact_iUnion fun i => isCompact_range (cont i)

theorem corners (cont : ∀ i, Continuous fun t : Radius => g i t) (steps : ∀ i, Broken (g i))
    (same : ∀ i j (s t : Radius), g i s = g j t → s = t ∧ ((s:ℝ) = 0 ∨ i = j))
    (twice : ∀ i, ∃ j, ∀ k, g i 0 = g k 0 → k = i ∨ k = j) : Corners (unionPaths g) := by
  intro x hx
  obtain ⟨i,s,rfl⟩ := mem_iUnion.mp hx
  have localize : ∃ u v, ∀ j, ∀ t : Radius, g j t = g i s →
      ∀ᶠ r : Radius in 𝓝 t, g j r ∈ leg (g i s) u ∪ leg (g i s) v := by
    rcases s.property.1.eq_or_lt with e|p
    · obtain ⟨j,two⟩ := twice i
      obtain ⟨u,hu⟩ := (steps i).start e.symm
      obtain ⟨v,hv⟩ := (steps j).start e.symm
      refine ⟨u,v,fun k t eq => ?_⟩
      obtain rfl := (same i k s t eq.symm).1
      rcases two k (by rw [e]; exact eq.symm) with rfl|rfl
      · exact hu.mono fun _ h => .inl h
      rw [← eq]; exact hv.mono fun _ h => .inr h
    obtain ⟨u,v,h⟩ := (steps i).positive p
    refine ⟨u,v,fun j t eq => ?_⟩
    obtain ⟨rfl,zero|rfl⟩ := same i j s t eq.symm
    · exact (p.ne' zero).elim
    exact h
  obtain ⟨u,v,near⟩ := localize
  obtain ⟨w,z,hw,hz,ne,incl⟩ := pair (g i s) u v
  have good : ∀ᶠ y in 𝓝 (g i s), ∀ j, ∀ t : Radius, g j t = y →
      g j t ∈ leg (g i s) u ∪ leg (g i s) v :=
    eventually_all.mpr fun j => (cont j).isClosedMap.eventually_nhds_fiber _ (near j)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp good
  refine ⟨r,hr,w,z,hw,hz,ne,?_⟩
  rintro y ⟨hy,hb⟩
  obtain ⟨j,t,rfl⟩ := mem_iUnion.mp hy
  exact incl (sub hb j t rfl)

#print axioms corners

end Diao.Bowl
end
