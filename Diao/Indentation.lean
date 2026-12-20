module

public import Diao.Relief

/-! A shifted wall meets the drawing away from the poles precisely on
the arms leaving into the negative side. An arm entering this side at
a pole contributes no ordinary intersection. -/

@[expose] public section

open Function Set Filter Topology

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)
open Diagram (Grid)

variable {A : Seam} {I : Type} {S : Strings I} {W : Set Sphere} {B : Adapted A S}

namespace Strings

def trace (S : Strings I) := ⋃ i, S.L i

lemma draws {x} (m : x ∈ S.trace) : x ∈ S.net.ink := by
  obtain ⟨i,h⟩ := mem_iUnion.mp m
  exact S.rod i h

variable [Finite I]

lemma only_here (S : Strings I) (x : Sphere) : ∀ᶠ z in 𝓝 x, ∀ i, z ∈ S.L i → x ∈ S.L i := by
  refine eventually_all.mpr fun i => ?_
  by_cases h : x ∈ S.L i
  · exact Eventually.of_forall fun _ _ => h
  exact ((S.arcs i).closed.isOpen_compl.eventually_mem h).mono fun _ m t => (m t).elim

lemma line_germ {z i} (m : z ∈ S.middle i) : ∀ᶠ w in 𝓝 z, w ∈ S.trace ↔ w ∈ S.middle i := by
  filter_upwards [S.only_here z,S.fin.isClosed.isOpen_compl.eventually_mem (S.off _ m)] with w h o
  refine ⟨fun r => ?_,fun k => mem_iUnion.mpr ⟨i,k.1⟩⟩
  obtain ⟨j,a⟩ := mem_iUnion.mp r
  obtain rfl := S.apart _ _ _ (h _ a) m.1 (S.off _ m)
  exact ⟨a,fun l => l.elim (fun e => o (e.symm ▸ S.start _)) (fun e => o (e.symm ▸ S.stop _))⟩

lemma approach_wall {x} (m : x ∈ A.J) (a : A.Along S) :
    ∀ᶠ z in 𝓝 x, z ∈ A.side false → z ∈ S.trace →
      ∃ u ∈ S.entrants x (A.side false), z ∈ S.middle u.2 := by
  by_cases h : x ∈ S.X
  · filter_upwards [S.near_node h] with z p s t
    obtain ⟨u,v,w⟩ := p (by rintro rfl; exact (A.reg false).off s m) (draws t)
    exact ⟨u,⟨v,A.near S a w.1 s⟩,w⟩
  filter_upwards [S.only_here x] with z p s t
  obtain ⟨i,r⟩ := mem_iUnion.mp t
  have off : x ∈ S.middle i := ⟨p i r,fun l => l.elim (fun e => h (e.symm ▸ S.start _))
    (fun e => h (e.symm ▸ S.stop _))⟩
  exact ((A.reg false).off (A.near S a r s off) m).elim

end Strings

namespace Relief

variable (H : Relief B W) {y : ℝ}

def aim (p : Grid) : Grid := H.shear p.1 (0,p.2)

@[fun_prop] lemma cont_aim : Continuous H.aim := by
  have c : Continuous (fun q : Grid => H.h q.2) := H.h.continuous.comp
    ((AddCircle.continuous_mk' _).comp continuous_snd)
  exact (continuous_const.sub (continuous_fst.mul c)).prodMk continuous_snd

@[simp] lemma aim_zero (y : ℝ) : H.aim (0,y) = (0,y) := by simp [aim,shear]

lemma forced {p : Grid} (d : 0 < p.1) (n : H.line p.1 (0,p.2) ∉ W) :
    B.line (H.aim p) ∈ A.side false := by
  have pos : 0 < H.h p.2 := (H.nonneg _).lt_of_ne fun z => by
    apply n
    rw [line,comp_apply,shear,show H.h _ = 0 from z.symm,mul_zero,sub_zero]
    exact (H.zero _).mp z.symm
  rw [B.depth]; simpa [aim,shear,signed] using mul_pos d pos

abbrev Entries (A : Seam) (S : Strings I) (W : Set Sphere) := A.entrances S W

structure Strike (H : Relief B W) (u : Entries A S W) where
  y : ℝ
  v : ℝ
  place : y ∈ Ioo (0:ℝ) 1
  join : B.line (0,y) = S.foot u.val
  germ : ∀ᶠ p in 𝓝 ((0,y) : Grid), B.line p ∈ S.middle u.val.2 ↔ p.1 < 0 ∧ p.2 = y + v*(-p.1)

lemma planned (u : Entries A S W) : Nonempty (Strike H u) := by
  obtain ⟨y,hy,e⟩ := B.coord (S.foot_mem u) u.property.1.1
  obtain ⟨v,h⟩ := B.straight _ ⟨S.foot_mem u,u.property.1.1⟩ false y hy e _ ⟨rfl,u.property.2⟩
  exact ⟨y,v,hy,e,by simpa [signed] using h⟩

def Strike.loc {H : Relief B W} {u : Entries A S W} (a : Strike H u) (d : ℝ) :=
  a.y + a.v*(d*H.h a.y)

lemma inner (hy : y ∈ Icc (0:ℝ) 1) (p : B.line (0,y) ∈ S.X) : y ∈ Ioo (0:ℝ) 1 := by
  refine ⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩
  · rintro rfl; exact B.free p
  rintro rfl
  exact B.free (by simpa [Equator.line,wrap,AddCircle.coe_period (1:ℝ)] using p)

variable [Finite I]

lemma near_pole (ymem : y ∈ Ioo (0:ℝ) 1) (m : B.line (0,y) ∈ W) (p : B.line (0,y) ∈ S.X) :
    ∀ᶠ q in 𝓝 ((0,y) : Grid), 0 < q.1 → H.line q.1 (0,q.2) ∉ W →
      H.line q.1 (0,q.2) ∉ S.trace := by
  have h : B.line (0,y) ∈ A.J := (B.at_wall _).mpr rfl
  let T := S.entrants (B.line (0,y)) (A.side false)
  have limit : ∀ᶠ q in 𝓝 ((0,y) : Grid), ∀ u ∈ T, B.line (H.aim q) ∈ S.middle u.2 → q.2 = y := by
    refine (eventually_all_finite (toFinite T)).mpr fun u hu => ?_
    obtain ⟨v,ev⟩ := B.straight _ ⟨p,h⟩ false _ ymem rfl _ hu
    have l : ∀ᶠ q in 𝓝 ((0,y) : Grid), |v*q.1| < 1 :=
      (continuous_const.mul continuous_fst).abs.continuousAt.eventually (eventually_lt_nhds (by simp))
    filter_upwards [H.cont_aim.continuousAt.eventually (by rw [aim_zero]; exact ev),l,
      continuous_snd.continuousAt.eventually (H.angle y m)] with q k lt ang t
    have a := ((k.mp t).2)
    change q.2 = y + v*(-(0-q.1*H.h q.2)) at a
    have e : |q.2-y| = |v*q.1| * |q.2-y| := by
      rw [ang,neg_sub,sub_zero,← mul_assoc] at a
      simpa [abs_mul] using congrArg abs (sub_eq_iff_eq_add'.mpr a)
    exact sub_eq_zero.mp (abs_eq_zero.mp (by nlinarith [abs_nonneg (q.2-y)]))
  have c := B.cont.comp H.cont_aim
  have ev := Strings.approach_wall h B.along
  filter_upwards [c.continuousAt.eventually (by rw [comp_apply,aim_zero]; exact ev),
    limit] with q k l d n t
  obtain ⟨u,hu,hit⟩ := k (H.forced d n) t
  apply n
  rw [l _ hu hit,line,comp_apply,H.at_pole _ m]; exact m

#print axioms near_pole

end Relief
end Diao.Plot
end
