module

public import Diao.Roof

/-!
Identify whole terminal sections, including gaps in an empty window.
First eliminate the label-dependent parametrization. The section at a
given signed depth depends only on the face, not on any of the lists.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

variable {n R : ℕ} {S s t u : ℝ}

namespace Square

lemma unique (hs : 0 < S) (hu : |u| ≤ S/4) (a : s ∈ Ico 0 (8*S)) (b : t ∈ Ico 0 (8*S))
    (e : place S s u = place S t u) : s = t := by
  obtain ⟨k,h⟩ := ((identify hs hu hu).mp e).2
  obtain ⟨_,_,one⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 8*S) s 0
  have hk : k = (0:ℤ) := (one k (by simpa [zsmul_eq_mul,h] using b)).trans
    (one 0 (by simpa using a)).symm
  simpa [hk] using h

lemma reduce (hs : 0 < S) (s : ℝ) :
    ∃ t ∈ Ico 0 (8*S), ∃ k : ℤ, s = t + k*(8*S) := by
  obtain ⟨k,h,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 8*S) s 0
  rw [zero_add,zsmul_eq_mul] at h
  exact ⟨_,h,k,(sub_add_cancel _ _).symm⟩

private lemma north (hs : 0 < S) (hu : |u| ≤ S/4) {x : ℝ} (hx : |x| ≤ S+u) :
    ∃ s : ℝ, place S s u = (x,S+u) := by
  have h (s : ℝ) (h : s ∈ Ico 0 (2*S)) : place S s u = (along S s u,S+u) := by
    have e : ⌊s/(2*S)⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg h.1 (by positivity),(div_lt_one (by positivity)).mpr h.2⟩
    simp only [place,e,Int.cast_zero,zero_mul,sub_zero,zpow_zero]; rfl
  obtain ⟨a,b⟩ := ends hu
  have c : Continuous (fun s => along S s u) := by unfold along ramp; fun_prop
  obtain ⟨s,hs',rfl⟩ := intermediate_value_Icc (by positivity : 0 ≤ 2*S) c.continuousOn
    (show x ∈ Icc (along S 0 u) (along S (2*S) u) by rw [a,b]; exact abs_le.mp hx)
  refine ⟨s,?_⟩
  rcases hs'.2.eq_or_lt with rfl|lt
  · dsimp only
    rw [b,show 2*S = 0+↑(1:ℤ)*(2*S) by simp,place_turn hs,h _ ⟨le_rfl,by positivity⟩,a]
    simp [turn]
  exact h _ ⟨hs'.1,lt⟩

theorem frame (hs : 0 < S) (hu : |u| ≤ S/4) (q : ℝ × ℝ) :
    ‖q‖ = S+u ↔ ∃ s ∈ Ico 0 (8*S), place S s u = q := by
  refine ⟨?_,fun ⟨s,_,e⟩ => e ▸ radius hs hu s⟩
  have turnTo (x : ℝ) (h : |x| ≤ S+u) (i : ℤ) (e : (turn ^ i) (x,S+u) = q) :
      ∃ s ∈ Ico 0 (8*S), place S s u = q := by
    obtain ⟨s,eq⟩ := north hs hu h
    rw [← eq,← place_turn hs] at e
    obtain ⟨t,ht,k,b⟩ := reduce hs (s + i*(2*S))
    rw [b,period hs] at e
    exact ⟨t,ht,e⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  obtain ⟨x,y⟩ := q
  simp only [max_eq_iff]
  rintro (⟨e,h⟩|⟨e,h⟩)
  · rcases le_total 0 x with l|l
    · rw [abs_of_nonneg l] at h e
      exact turnTo (-y) (by rw [abs_neg,← e]; exact h) 1 (by simp [turn,e])
    rw [abs_of_nonpos l] at h e
    exact turnTo y (by rw [← e]; exact h) 3 (by
      rw [← e]; norm_num [turn,pow_succ,IsometryEquiv.mul_apply])
  rcases le_total 0 y with l|l
  · rw [abs_of_nonneg l] at h e
    exact turnTo x (by rw [← e]; exact h) 0 (by simp [e])
  rw [abs_of_nonpos l] at h e
  exact turnTo (-x) (by rw [abs_neg,← e]; exact h) 2 (by
    rw [← e]; norm_num [turn,pow_succ,IsometryEquiv.mul_apply])

end Square

def Face.sectionAt (W : Face R S) (u : ℝ) :=
  (fun s => Square.place S s (W.relief s + u)) '' Ico 0 (8*S)

open Belt

namespace Window

variable {W : Window n} {f : Profile W.S W.marks}

theorem section_eq (h : W.Exact f) (w : unitInterval) :
    (fun x => band W.S W.marks f.value x w) '' Ico 0 (period n) =
      W.face.sectionAt (depth W.S w) := by
  have hs := W.face.pos
  have eq (x s) (hs' : s ∈ Ico 0 (8*W.S)) (k : ℤ)
      (e : abscissa W.S W.marks x = s+k*(8*W.S)) :
      band W.S W.marks f.value x w = Square.place W.S s (W.face.relief s + depth W.S w) := by
    rw [band,h _ _ hs' _ e,e,Square.period hs]
  ext q
  constructor
  · rintro ⟨x,_,rfl⟩
    obtain ⟨s,hs',k,e⟩ := Square.reduce hs (abscissa W.S W.marks x)
    exact ⟨s,hs',(eq x s hs' k e).symm⟩
  rintro ⟨s,hs',rfl⟩
  obtain ⟨k,hk,_⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 8*W.S) s
    (abscissa W.S W.marks 0)
  rw [zsmul_eq_mul,← (seam W.S W.marks).1] at hk
  have c : Continuous (abscissa W.S W.marks) :=
    (coord_cont W.S (p := fun _ : ℝ => W.marks) (fun _ => continuous_const) continuous_id).1
  obtain ⟨x,hx,e⟩ := intermediate_value_Ico (pos n).le c.continuousOn hk
  exact ⟨x,hx,eq x s hs' k e⟩

def slice (F : Domain n → Space) (w z : unitInterval) :=
  range (fun x : AddCircle (period n) => F (x,w,z))

theorem slice_eq (h : W.Exact f) {F : Domain n → Space} {t : ℝ} {z : unitInterval}
    (w : unitInterval) (collar : ∀ x ∈ Ico 0 (period n),
      F (x,w,z) = atLevel (band W.S W.marks f.value x w) t) :
    slice F w z = (fun p => atLevel p t) '' W.face.sectionAt (depth W.S w) := by
  let _ : Fact (0 < period n) := ⟨pos n⟩
  rw [← section_eq h,image_image]
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    let s := AddCircle.equivIco (period n) 0 x
    have hs : s.val ∈ Ico 0 (period n) := by simpa using s.property
    refine ⟨s.val,hs,?_⟩
    dsimp only
    rw [← collar s.val hs,show (s.val : AddCircle (period n)) = x from AddCircle.coe_equivIco]
  rintro ⟨s,hs,rfl⟩
  exact ⟨s,collar s hs⟩

end Window

#print axioms Square.frame
#print axioms Window.section_eq
#print axioms Window.slice_eq

end Diao
end
