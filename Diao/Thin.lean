module

public import Diao.Signals

/-! A common angular width, then an arbitrarily small transverse
width. In each rectangle the spokes obey their individual equations;
on the rest of the strip the equations exhaust the shadow. -/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao.Signals
open Diagram (Grid)
open Surgery (Sphere)

variable {J : Type} {q : ℕ} (P : Signals q J) (d r : ℝ)

def box (j : J) : Set Grid := Icc (-r) r ×ˢ Icc (P.mid (.inr j)-d) (P.mid (.inr j)+d)

structure Slim (P : Signals q J) (d r : ℝ) : Prop where
  width : 0 < d
  pos : 0 < r
  bounds : ∀ i, d < P.mid i ∧ P.mid i + d < 1
  gap : ∀ i j, P.mid i < P.mid j → P.mid i + d < P.mid j - d
  tilt : ∀ i b, ∀ v ∈ P.rate i b, ∀ x : ℝ, |x| ≤ 3*r → |v*x| < d

def Exact (f : Grid → Sphere) (U : Set Sphere) :=
  ∀ (x : ℝ), |x| ≤ 3*r → ∀ y ∈ Icc (0:ℝ) 1, ∀ b, 0 ≤ signed b x →
    (∀ j, (x,y) ≠ (0,P.mid (.inr j))) → (f (x,y) ∈ U ↔ P.hits b x y)

variable {P d r} {f : Grid → Sphere} {U : Set Sphere}

lemma in_box (j : J) (z : Grid) : z ∈ P.box d r j ↔ |z.1| ≤ r ∧ |z.2-P.mid (.inr j)| ≤ d := by
  simp only [box,mem_prod,mem_Icc,abs_le]; constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a,by linarith,by linarith⟩

lemma inner_box (j : J) (z : Grid) : z ∈ interior (P.box d r j) ↔
    |z.1| < r ∧ |z.2-P.mid (.inr j)| < d := by
  simp only [box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo,abs_lt]
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a,by linarith,by linarith⟩

lemma compact_box (j) : IsCompact (P.box d r j) := isCompact_Icc.prod isCompact_Icc

lemma Slim.fits (h : P.Slim d r) {j z} (a : z ∈ P.box d r j) : z.2 ∈ Ioo (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (sub_pos.mpr (h.bounds _).1) a.2.1,a.2.2.trans_lt (h.bounds _).2⟩

lemma Slim.est (h : P.Slim d r) {i b v x} (a : v ∈ P.rate i b) (k : |x| ≤ 3*r) :
    P.mid i+v*x ∈ Ioo (P.mid i-d) (P.mid i+d) := by
  obtain ⟨l,u⟩ := abs_lt.mp (h.tilt _ _ v a _ k)
  constructor <;> linarith

lemma Slim.separation (h : P.Slim d r) {i l b a v w x} (s : v ∈ P.rate i b) (t : w ∈ P.rate l a)
    (k : |x| ≤ 3*r) (lt : P.mid i < P.mid l) : P.mid i+v*x < P.mid l+w*x :=
  (h.est s k).2.trans ((h.gap _ _ lt).trans (h.est t k).1)

theorem Local.thin [Finite J] (a : P.Local f U) {G : J → Grid → Prop}
    (near : ∀ j, ∀ᶠ z in 𝓝 ((0,P.mid (.inr j)) : Grid), G j z) :
    ∃ d > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), P.Slim d r ∧ P.Exact r f U ∧ ∀ j, ∀ z ∈ P.box d r j, G j z := by
  have bounds : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i, d < P.mid i ∧ P.mid i+d < 1 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_lt_nhds (P.inner i).1,eventually_lt_nhds (sub_pos.mpr (P.inner i).2)] with d l u
    exact ⟨l,by linarith⟩
  have gap : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i j, P.mid i < P.mid j → P.mid i+d < P.mid j-d := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h => ?_
    filter_upwards [eventually_lt_nhds (half_pos (sub_pos.mpr h))] with d l; linarith
  have good : ∀ᶠ d in 𝓝 (0:ℝ), ∀ j, ∀ z ∈ P.box d d j, G j z := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨t,h,m⟩ := nhds_basis_closedBall.mem_iff.mp (near j)
    filter_upwards [eventually_lt_nhds h] with d l z k
    apply m
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero]
    rw [in_box] at k; exact (max_le k.1 k.2).trans l.le
  obtain ⟨d,hd,l,g,e⟩ := (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) |>.and
    (eventually_nhdsWithin_of_eventually_nhds (bounds.and (gap.and good)))).exists
  have pos : 0 < d := hd
  have tilt : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i b, ∀ v ∈ P.rate i b, |v*x| < d := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => (P.fin _ _).eventually_all.mpr fun v _ => ?_
    exact (show Continuous (fun x : ℝ => |v*x|) by fun_prop).continuousAt.eventually
      (eventually_lt_nhds (by simpa using pos))
  obtain ⟨t,ht,m⟩ := nhds_basis_closedBall.mem_iff.mp (tilt.and a.strip)
  refine ⟨d,pos,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    ((eventually_lt_nhds pos).and (eventually_lt_nhds (show 0 < t/3 by positivity)))] with r h k
  have law (x : ℝ) (hx : |x| ≤ 3*r) := m (show x ∈ closedBall 0 t by
    rw [mem_closedBall,Real.dist_eq,sub_zero]; linarith [k.2])
  exact ⟨⟨pos,h,l,g,fun i b v hv x hx => (law x hx).1 i b v hv⟩,fun x hx => (law x hx).2,
    fun j z hz => e j z ((in_box j z).mpr ⟨((in_box j z).mp hz).1.trans k.1.le,((in_box j z).mp hz).2⟩)⟩

#print axioms Local.thin

end Diao.Signals
end
