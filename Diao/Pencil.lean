module

public import Diao.Alignment

/-! Clamped linear interpolation in the transverse coordinate, on
increasing real lifts before passing to angular coordinates. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Plot
open Diagram (Grid)

structure Pencil where
  y : ℝ → ℝ → ℝ
  cont : Continuous (fun z : Grid => y z.1 z.2)
  inc : ∀ x, StrictMono (y x)
  zero : ∀ x, y x 0 = 0
  one : ∀ x, y x 1 = 1

namespace Pencil

def part (l r x : ℝ) := max 0 (min 1 ((x-l)/(r-l)))

def blend (l r : ℝ) (a b : Pencil) : Pencil where
  y x u := (1-part l r x)*a.y x u + part l r x*b.y x u
  cont := by
    have h : Continuous (fun z : Grid => part l r z.1) := by unfold part; fun_prop
    exact ((continuous_const.sub h).mul a.cont).add (h.mul b.cont)
  inc x u v t := by
    have lo : 0 ≤ part l r x := le_max_left _ _
    have hi : part l r x ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rcases lo.eq_or_lt with k|k
    · simpa only [← k,sub_zero,one_mul,zero_mul,add_zero] using (a.inc x t)
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (a.inc x t).le (sub_nonneg.mpr hi))
      (mul_lt_mul_of_pos_left (b.inc x t) k)
  zero x := by simp [a.zero,b.zero]
  one x := by simp [a.one,b.one]

def const (e : ℝ ≃o ℝ) (z : e 0 = 0) (o : e 1 = 1) : Pencil :=
  ⟨fun _ => e,e.continuous.comp continuous_snd,fun _ => e.strictMono,fun _ => z,fun _ => o⟩

variable {a b : Pencil} {l r x u c v : ℝ}

lemma left (m : l < r) (k : x ≤ l) : (blend l r a b).y x u = a.y x u := by
  have t : part l r x = 0 := max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) (sub_nonneg.mpr m.le)))
  simp [blend,t]

lemma right (m : l < r) (k : r ≤ x) : (blend l r a b).y x u = b.y x u := by
  have t : part l r x = 1 := by rw [part,min_eq_left ((one_le_div (sub_pos.mpr m)).mpr
    (sub_le_sub_right k _)),max_eq_right zero_le_one]
  simp [blend,t]

lemma along (m : l < r) (k : x ∈ Icc l r) (s : a.y x u = c+v*l) (t : b.y x u = c+v*r) :
    (blend l r a b).y x u = c+v*x := by
  have p := sub_pos.mpr m
  have j : part l r x = (x-l)/(r-l) := by
    rw [part,min_eq_right ((div_le_one p).mpr (sub_le_sub_right k.2 _)),
      max_eq_right (div_nonneg (sub_nonneg.mpr k.1) p.le)]
  simp only [blend,s,t,j]; field_simp; ring

lemma fixed (a b : Pencil) (l r x u y) (s : a.y x u = y) (t : b.y x u = y) :
    (blend l r a b).y x u = y := by simp only [blend,s,t]; ring

variable (a)

lemma inside (x : ℝ) {t} (m : t ∈ Ico (0:ℝ) 1) : a.y x t ∈ Ico (0:ℝ) 1 :=
  ⟨(a.zero x).symm.trans_le ((a.inc x).monotone m.1),(a.inc x m.2).trans_eq (a.one x)⟩

def family : C(ℝ,C(ℝ,Phase)) :=
  (⟨fun z : Grid => (a.y z.2 z.1 : Phase),
    (AddCircle.continuous_mk' _).comp (a.cont.comp continuous_swap)⟩ : C(Grid,Phase)).curry

def angle (x : ℝ) (z : Phase) := AddCircle.liftIco (1:ℝ) 0 a.family z x

lemma coe (x : ℝ) {t : ℝ} (m : t ∈ Ico (0:ℝ) 1) : a.angle x t = (a.y x t : Phase) := by
  rw [angle,AddCircle.liftIco_zero_coe_apply m]; rfl

lemma continuous : Continuous (fun z : Cylinder => a.angle z.1 z.2) := by
  have e : a.family 0 = a.family 1 := by
    ext x
    change (a.y x 0 : Phase) = a.y x 1
    rw [a.zero,a.one,AddCircle.coe_zero,AddCircle.coe_period]
  exact ((AddCircle.liftIco_zero_continuous e a.family.continuous.continuousOn).comp continuous_snd).eval
    continuous_fst

lemma bij (x : ℝ) : Bijective (a.angle x) := by
  constructor
  · intro u v eq
    obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico u
    obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico v
    rw [a.coe x hs,a.coe x ht] at eq
    rw [(a.inc x).injective (Paint.Circular.inj (a.inside x hs) (a.inside x ht) eq)]
  intro z
  obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico z
  have co : Continuous (a.y x) := a.cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one co.continuousOn
    (show s ∈ Icc (a.y x 0) (a.y x 1) by rw [a.zero,a.one]; exact Ico_subset_Icc_self hs)
  have lt := (a.inc x).lt_iff_lt.mp (e.trans_lt (hs.2.trans_eq (a.one x).symm))
  exact ⟨t,by rw [a.coe _ ⟨ht.1,lt⟩,e]⟩

#print axioms continuous
#print axioms bij

end Pencil
end Diao.Plot
end
