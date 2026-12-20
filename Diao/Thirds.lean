module

public import Diao.Strings
public import Diao.Partition

/-!
Every directed edge of the diagram, including a loop, gives three
embedded arcs on the diagram sphere. The preceding and following thirds
give access to both ends through the complement of each arc.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao
open Surgery (Sphere)

namespace Plot

theorem approach {x y : Sphere} {U : Set Sphere} (a : Path x y) (i : Injective a)
    (m : ∀ t ∈ Ioo (0:unitInterval) 1, a t ∈ U) : Access U x := by
  let b : Path x (a ⟨1/2,by constructor <;> norm_num⟩) :=
    ⟨⟨fun t => a ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩,
      a.continuous.comp (by fun_prop)⟩,by simp,rfl⟩
  have hit (t : unitInterval) (pos : 0 < t) : b t ∈ U := by
    have hp : (0:ℝ) < t.val := pos
    exact m _ ⟨show (0:ℝ) < t.val/2 by linarith,show t.val/2 < 1 by linarith [t.property.2]⟩
  refine ⟨_,hit 1 zero_lt_one,.inr ⟨b,?_,?_⟩⟩
  · exact fun _ _ e => Subtype.ext ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp
      (congrArg Subtype.val (i e)))
  rintro _ ⟨t,rfl⟩
  rcases eq_or_lt_of_le (bot_le : (0:unitInterval) ≤ t) with rfl|lt
  · exact .inl b.source
  exact .inr (hit t lt)

theorem completion {x y : Sphere} (a : Path x y) (i : Injective a)
    (l : Access (range a)ᶜ x) (r : Access (range a)ᶜ y) : Edge x y (range a) := by
  have ne : x ≠ y := fun e => zero_ne_one (i (a.source.trans (e.trans a.target.symm)))
  obtain ⟨b,j,h⟩ := connect (isCompact_range a.continuous).isClosed.isOpen_compl
    (arc_off i l.choose_spec.1).2 l r ne
  refine ⟨a,b,i,j,subset_antisymm ?_ (pair_subset_iff.mpr ⟨⟨a.source_mem_range,b.source_mem_range⟩,
    ⟨a.target_mem_range,b.target_mem_range⟩⟩),rfl⟩
  exact fun _ m => (h m.2).imp_right fun h => h.resolve_right (fun k => k m.1)

end Plot

namespace Diagram.Edges

variable {D : Diagram} {T : Set Space} (E : Edges D T)

abbrev Index (D : Diagram) (T : Set Space) := D.sites T × Fin 3

def time (j : Fin 3) (t : unitInterval) := (j.val + t.val)/3

lemma valid (j t) : time j t ∈ Icc (0:ℝ) 1 := by
  have a : (j.val:ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
  unfold time; constructor <;> linarith [t.property.1,t.property.2,Nat.cast_nonneg (α := ℝ) j.val]

lemma mid (j : Fin 3) {t} (h : t ∈ Ioo (0:unitInterval) 1) : time j t ∈ Ioo (0:ℝ) 1 := by
  have a : (j.val:ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
  unfold time; constructor <;> linarith [show 0 < t.val from h.1,show t.val < 1 from h.2,
    Nat.cast_nonneg (α := ℝ) j.val]

def loc (i : D.sites T) (t : ℝ) := D.upper (E.path i t)

def point (i : Index D T) (t : unitInterval) := E.loc i.1 (time i.2 t)

def run (i : Index D T) : Path (E.point i 0) (E.point i 1) where
  toFun := E.point i
  continuous_toFun := D.continuous_upper.comp ((E.continuous_path _).comp (by unfold time; fun_prop))
  source' := rfl
  target' := rfl

lemma loc_eq {i j} {x y} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (e : E.loc i x = E.loc j y) : i = j ∧ x = y := by
  have k := D.upper_inj (E.closed_sub i (mem_image_of_mem _ (Ioo_subset_Icc_self hx)))
    (E.closed_sub j (mem_image_of_mem _ hy)) e
  have m := (E.off_iff i (Ioo_subset_Icc_self hx)).mpr hx
  rw [k] at m
  exact E.unique_off hx ((E.off_iff j hy).mp m) k

lemma run_inj (i : Index D T) : Injective (E.run i) := by
  intro s t e
  have a := E.loc_eq (i := i.1) (j := i.1) (x := time i.2 s) (y := time i.2 t)
  have b := E.loc_eq (i := i.1) (j := i.1) (x := time i.2 t) (y := time i.2 s)
  have d : time i.2 s = time i.2 t := by
    by_cases h : time i.2 s ∈ Ioo (0:ℝ) 1
    · exact (a h (valid _ _) e).2
    by_cases k : time i.2 t ∈ Ioo (0:ℝ) 1
    · exact (b k (valid _ _) e.symm).2.symm
    have h₁ := valid i.2 s
    have h₂ := valid i.2 t
    simp only [mem_Ioo,mem_Icc] at h k h₁ h₂
    have small : |time i.2 s - time i.2 t| < 1 := by
      rw [abs_lt]; unfold time; constructor <;> linarith [s.property.1,s.property.2,t.property.1,t.property.2]
    rw [abs_lt] at small
    grind
  exact Subtype.ext (add_left_cancel ((div_left_inj₀ (by norm_num : (3:ℝ) ≠ 0)).mp d))

lemma unique_third {i j : Index D T} {s t} (h : s ∈ Ioo (0:unitInterval) 1)
    (e : E.point i s = E.point j t) : i = j := by
  obtain ⟨a,b⟩ := E.loc_eq (i := i.1) (j := j.1) (mid i.2 h) (valid j.2 t) e
  refine Prod.ext a (Fin.ext ?_)
  by_contra ne
  have hp : 0 < s.val := h.1
  have hl : s.val < 1 := h.2
  unfold time at b
  rcases lt_or_gt_of_ne ne with lt|lt
  · have le : (i.2.val:ℝ)+1 ≤ j.2.val := by exact_mod_cast lt
    linarith [t.property.1]
  have le : (j.2.val:ℝ)+1 ≤ i.2.val := by exact_mod_cast lt
  linarith [t.property.2]

theorem third (i : Index D T) : Plot.Edge (E.point i 0) (E.point i 1) (range (E.point i)) := by
  have start : ∃ j, j ≠ i ∧ E.point j 1 = E.point i 0 := by
    obtain ⟨k,a⟩ := i
    fin_cases a
    · refine ⟨(E.following.symm k,2),by simp,?_⟩
      norm_num [point,loc,time,show (2+1:ℝ)/3 = 1 by norm_num,E.endpoints]
    · exact ⟨(k,0),by simp,by norm_num [point,time]⟩
    exact ⟨(k,1),by simp,by norm_num [point,time]⟩
  have stop : ∃ j, j ≠ i ∧ E.point j 0 = E.point i 1 := by
    obtain ⟨k,a⟩ := i
    fin_cases a
    · exact ⟨(k,1),by simp,by norm_num [point,time]⟩
    · exact ⟨(k,2),by simp,by norm_num [point,time]⟩
    refine ⟨(E.following k,0),by simp,?_⟩
    norm_num [point,loc,time,show (2+1:ℝ)/3 = 1 by norm_num,E.endpoints]
  apply Plot.completion (E.run i) (E.run_inj i)
  · obtain ⟨j,ne,e⟩ := start
    convert Plot.approach (E.run j).symm (Path.injective_symm_iff.mpr (E.run_inj j))
      (U := (range (E.run i))ᶜ) ?_ using 1
    · exact e.symm
    rintro s hs ⟨t,eq⟩
    exact ne (E.unique_third (i := j) (j := i) (s := unitInterval.symm s) (t := t)
      ⟨by rw [unitInterval.lt_symm_comm,unitInterval.symm_zero]; exact hs.2,
        by rw [unitInterval.symm_lt_comm,unitInterval.symm_one]; exact hs.1⟩ eq.symm)
  obtain ⟨j,ne,e⟩ := stop
  have h : Plot.Access (range (E.run i))ᶜ (E.point j 0) := Plot.approach (E.run j) (E.run_inj j)
    fun _ hs ⟨t,eq⟩ => ne (E.unique_third (i := j) (j := i) (t := t) hs eq.symm)
  rwa [e] at h

#print axioms third

end Diagram.Edges
end Diao
end
