module

public import Diao.Spoked
public import Diao.Spacing

/-! Interpolation in an open interval and on a circle. A continuous
map need not be monotone between its singleton fibres. -/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao.Paint
open Plot (Phase)

theorem interpolate {S : Set ℝ} {f : ℝ → ℝ} {a b : ℝ} (fin : S.Finite)
    (sub : S ⊆ Ioo a b) (h : MapsTo f S (Ioo a b)) (inc : StrictMonoOn f S) :
    ∃ e : ℝ ≃o ℝ, EqOn e f S ∧ ∀ z ∉ Ioo a b, e z = z := by
  let s := fin.toFinset
  let p := s.orderIsoOfFin rfl
  let x (i : ℕ) := if l : i < s.card then (p ⟨i,l⟩).val else a
  have at_i (i) (l : i < s.card) : x i = (p ⟨i,l⟩).val := dite_eq_left l
  have mem (i) (l : i < s.card) : x i ∈ S := by
    rw [at_i i l]; exact fin.mem_toFinset.mp (p ⟨i,l⟩).property
  obtain ⟨e,hit,out⟩ := spacing (n := s.card) (f := x) (g := f ∘ x)
    (fun i l => ⟨sub (mem i l),h (mem i l)⟩) (by
      intro i j ij l
      have k := ij.trans l
      have d : x i < x j := by rw [at_i i k,at_i j l]; exact p.strictMono (show _ < _ from ij)
      exact ⟨d,inc (mem i k) (mem j l) d⟩)
  refine ⟨e,fun t ht => ?_,out⟩
  obtain ⟨i,v⟩ := p.surjective ⟨t,fin.mem_toFinset.mpr ht⟩
  have eq : x i = t := (at_i _ i.isLt).trans (congrArg Subtype.val v)
  rw [← eq]; exact hit _ i.isLt

namespace Circular

abbrev J := Ioo (0:ℝ) 1
abbrev I := Ico (0:ℝ) 1

lemma inj : InjOn (fun t : ℝ => (t : Phase)) I := by
  simpa using AddCircle.injOn_coe_Ico (1:ℝ) 0

def coord (z : Phase) := (AddCircle.equivIco 1 0 z).val

lemma rep (z) : coord z ∈ I ∧ (coord z : Phase) = z :=
  ⟨by simpa only [coord,I,zero_add] using (AddCircle.equivIco 1 0 z).property,AddCircle.coe_equivIco⟩

lemma nonzero {t} (ht : t ∈ J) : (t : Phase) ≠ 0 := by
  intro m
  rw [← AddCircle.coe_zero] at m
  exact ht.1.ne' (inj (Ioo_subset_Ico_self ht) (left_mem_Ico.mpr one_pos) m)

lemma mid {z} (h : z ≠ (0:Phase)) : coord z ∈ J := by
  obtain ⟨l,r⟩ := (rep z).1
  exact ⟨l.lt_of_ne (fun k => h (by rw [← (rep z).2,← k,AddCircle.coe_zero])),r⟩

lemma unwrap {z} (h : z ≠ (0:Phase)) : ContinuousAt coord z := by
  exact continuousAt_subtypeVal.comp (AddCircle.continuousAt_equivIco 1 0 (by simpa using h))

theorem wrap (e : ℝ ≃o ℝ) (a : e 0 = 0) (b : e 1 = 1) :
    ∃ h : Phase ≃ₜ Phase, ∀ t ∈ I, h t = (e t : Phase) := by
  let f := AddCircle.liftIco (1:ℝ) 0 fun t => (e t : Phase)
  have c : Continuous f := AddCircle.liftIco_zero_continuous (by rw [a,b,AddCircle.coe_zero,AddCircle.coe_period])
    (by fun_prop)
  have eq (t) (m : t ∈ I) : f t = (e t : Phase) := AddCircle.liftIco_zero_coe_apply m
  have bounds (t) : e t ∈ I ↔ t ∈ I := by
    simpa only [I,mem_Ico,a,b] using and_congr (e.le_iff_le (x := 0) (y := t)) (e.lt_iff_lt (x := t) (y := 1))
  have bij : Bijective f := by
    constructor
    · intro x y k
      obtain ⟨t,l,rfl⟩ := AddCircle.eq_coe_Ico x
      obtain ⟨s,m,rfl⟩ := AddCircle.eq_coe_Ico y
      rw [eq t l,eq s m] at k
      rw [e.injective (inj ((bounds _).mpr l) ((bounds _).mpr m) k)]
    intro z
    obtain ⟨t,m,rfl⟩ := AddCircle.eq_coe_Ico z
    obtain ⟨s,rfl⟩ := e.surjective t
    exact ⟨s,eq s ((bounds _).mp m)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) c,eq⟩

variable {S : Set ℝ} {f : ℝ → ℝ}

private theorem trend (fin : S.Finite) (bt : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z →
    (f x < f y ∧ f y < f z) ∨ (f z < f y ∧ f y < f x)) (ic : InjOn f S) :
    StrictMonoOn f S ∨ StrictAntiOn f S := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · exact .inl fun _ hx => hx.elim
  obtain ⟨a,ha,lo⟩ := fin.isCompact.exists_isMinOn h continuousOn_id
  obtain ⟨b,hb,hi⟩ := fin.isCompact.exists_isMaxOn h continuousOn_id
  have test (u) (hu : u ∈ S) (lt : a < u) : f a < f b ↔ f a < f u := by
    rcases (show u ≤ b from hi hu).eq_or_lt with rfl|l
    · exact Iff.rfl
    rcases bt _ ha _ hu _ hb lt l with ⟨k,m⟩|⟨k,m⟩ <;> grind
  have step (u) (hu : u ∈ S) (v) (hv : v ∈ S) (lt : u < v) : f a < f b ↔ f u < f v := by
    rcases (show a ≤ u from lo hu).eq_or_lt with e|l
    · rw [← e]; exact test _ hv (e.trans_lt lt)
    rw [test _ hu l]
    rcases bt _ ha _ hu _ hv l lt with ⟨k,m⟩|⟨k,m⟩ <;> grind
  by_cases e : f a < f b
  · exact .inl fun u hu v hv lt => (step u hu v hv lt).mp e
  exact .inr fun u hu v hv lt => lt_of_le_of_ne (le_of_not_gt (mt (step u hu v hv lt).mpr e))
    fun m => lt.ne (ic hu hv m.symm)

theorem fit (fin : S.Finite) (sub : S ⊆ J) (h : MapsTo f S J) (ic : InjOn f S)
    (large : 2 < S.ncard → ContinuousOn f J ∧ ∀ x ∈ S, ∀ y ∈ J, f x = f y → x = y) :
    ∃ w : Phase ≃ₜ Phase, w 0 = 0 ∧ ∀ x ∈ S, w x = (f x : Phase) := by
  have bt (x) (hx : x ∈ S) (y) (hy : y ∈ S) (z) (hz : z ∈ S) (a : x < y) (b : y < z) :
      (f x < f y ∧ f y < f z) ∨ (f z < f y ∧ f y < f x) := by
    have three : ({x,y,z} : Set ℝ).ncard = 3 := ncard_eq_three.mpr ⟨_,_,_,a.ne,(a.trans b).ne,b.ne,rfl⟩
    have le := ncard_le_ncard (show ({x,y,z} : Set ℝ) ⊆ S from
      insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))) fin
    obtain ⟨c,solo⟩ := large (by omega)
    have m : Icc x y ⊆ J := Icc_subset_Ioo (sub hx).1 (sub hy).2
    have n : Icc y z ⊆ J := Icc_subset_Ioo (sub hy).1 (sub hz).2
    have r : f z ∉ f '' Icc x y := by
      rintro ⟨w,hw,e⟩; exact b.not_ge ((solo z hz w (m hw) e.symm).trans_le hw.2)
    have l : f x ∉ f '' Icc y z := by
      rintro ⟨w,hw,e⟩; exact a.not_ge (hw.1.trans_eq (solo x hx w (n hw) e.symm).symm)
    have t : f z ∉ Icc (f x) (f y) := fun h => r (intermediate_value_Icc a.le (c.mono m) h)
    have v : f z ∉ Icc (f y) (f x) := fun h => r (intermediate_value_Icc' a.le (c.mono m) h)
    have k : f x ∉ Icc (f y) (f z) := fun h => l (intermediate_value_Icc b.le (c.mono n) h)
    have j : f x ∉ Icc (f z) (f y) := fun h => l (intermediate_value_Icc' b.le (c.mono n) h)
    simp only [mem_Icc] at t v k j
    grind
  have inc {g : ℝ → ℝ} (bound : MapsTo g S J) (mono : StrictMonoOn g S) :
      ∃ w : Phase ≃ₜ Phase, w 0 = 0 ∧ ∀ x ∈ S, w x = (g x : Phase) := by
    obtain ⟨e,m,out⟩ := interpolate fin sub bound mono
    have z := out 0 (by simp)
    obtain ⟨w,t⟩ := wrap e z (out 1 (by simp))
    refine ⟨w,by simpa [z] using t 0 (left_mem_Ico.mpr one_pos),fun x hx => ?_⟩
    rw [t x (Ioo_subset_Ico_self (sub hx)),m hx]
  rcases trend fin bt ic with r|r
  · exact inc h r
  obtain ⟨w,m,v⟩ := inc (g := fun x => 1-f x)
    (fun x hx => ⟨sub_pos.mpr (h hx).2,sub_lt_self _ (h hx).1⟩)
    (fun _ hx _ hy e => sub_lt_sub_left (r hx hy e) _)
  refine ⟨w.trans (Homeomorph.neg _),by simp [m],fun x hx => ?_⟩
  change -w x = _
  rw [v x hx,AddCircle.coe_sub,AddCircle.coe_period]; simp

#print axioms fit

end Circular
end Diao.Paint
end
