module

public import Diao.Reed

/-! Coordinates on the whole square cylinder, including the return
face. The transverse order isomorphism places both rims and both
vertical edges of every aperture. -/

@[expose] public section

open Set Function Topology Metric

noncomputable section
namespace Diao.Rack
open Diagram (Grid)
open Plot (Phase Cylinder Pencil)

variable {R k : ℕ} {D r : ℝ} {p : Space}

structure Drum (R : ℕ) (D r : ℝ) where
  axis : ℝ ≃o ℝ
  zero : axis 0 = 0
  tip : ∀ b, axis (signed b D) = signed b (2*r)
  rim : ∀ b, axis (signed b (aperture R)) = signed b r
  turn : Space → Phase
  cont : ContinuousOn turn (barrel D)
  top : ∀ p ∈ barrel D, ∀ y, |y| ≤ D/2 → (turn p = (azimuth D y : Phase) ↔ p 1 = y ∧ p 2 = 0)
  inj : ∀ p ∈ barrel D, ∀ q ∈ barrel D, p 0 = q 0 → turn p = turn q → p = q
  full : ∀ x ∈ Icc (-D) D, ∀ z, ∃ p ∈ barrel D, p 0 = x ∧ turn p = z

private theorem wheel (h : 0 < D) : ∃ e : Phase → Grid, IsClosedEmbedding e ∧
    range e = sphere 0 D ∧ ∀ y : ℝ, |y| ≤ D/2 → e (azimuth D y) = (y,D) := by
  have f : ∃ e : Phase → Grid, IsClosedEmbedding e ∧ range e = sphere 0 D ∧
      ∀ x : ℝ, e x = Square.place D (3*D+8*D*x) 0 := by
    have a := Paint.perimeter h 0
    unfold Label at a
    rw [show Belt.period 0 = 1 by norm_num [Belt.period,Belt.gaps]] at a
    simpa only [div_one] using a
  obtain ⟨e,emb,ran,eq⟩ := f
  refine ⟨fun z => e (z-(3/8:ℝ)),emb.comp (Homeomorph.subRight _).isClosedEmbedding,
    ((Homeomorph.subRight (↑(3/8:ℝ) : Phase)).surjective.range_comp _).trans ran,?_⟩
  intro y k
  dsimp only
  rw [← AddCircle.coe_sub,eq,show 3*D+8*D*(azimuth D y-3/8) = y+D by unfold azimuth; field_simp; ring,
    Square.straight h (x := y+D) (u := 0) (by constructor <;> linarith [(abs_le.mp k).1,(abs_le.mp k).2])
      (by rw [abs_zero]; positivity),add_sub_cancel_right,add_zero]

theorem drum (B : Rack R k D) (pos : 0 < r) : Nonempty (Drum R D r) := by
  have h := B.endFace.pos
  have a := B.hole_pos
  have l : aperture R < D := by unfold aperture; linarith [B.size,B.room]
  obtain ⟨u,hit,out⟩ := Paint.interpolate (f := fun _ => D/2) (finite_singleton (aperture R))
    (singleton_subset_iff.mpr (show aperture R ∈ Ioo 0 D from ⟨a,l⟩))
    (fun _ _ => ⟨half_pos h,half_lt_self h⟩) (by rintro _ rfl _ rfl e; exact (lt_irrefl _ e).elim)
  let v := (OrderIso.neg ℝ).trans (u.dual.trans (OrderIso.neg ℝ).symm)
  let axis := (u.trans v).trans (OrderIso.mulLeft₀ (2*r/D) (by positivity))
  have rule (x) : axis x = 2*r/D * -u (-u x) := rfl
  have zero : axis 0 = 0 := by simp [rule,out 0 (by simp)]
  have both {x y : ℝ} (p : 0 < x) (q : 0 < y) (m : u x = y) (b) :
      axis (signed b x) = signed b (2*r/D*y) := by
    cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,rule]
    · rw [out (-x) (fun t => by linarith [t.1]),neg_neg,m,mul_neg]
    rw [m,out (-y) (fun t => by linarith [t.1]),neg_neg]
  obtain ⟨e,emb,ran,top⟩ := wheel h
  let F (p : Space) : Grid := (p 1,p 2+D)
  let t := invFun e ∘ F
  have rel (p) (m : p ∈ barrel D) : e (t p) = F p := invFun_eq
    (ran.symm.subset (mem_sphere_zero_iff_norm.mpr m.2))
  have cf : Continuous F := by unfold F; fun_prop
  refine ⟨⟨axis,zero,fun b => ?_,fun b => ?_,t,
    emb.isEmbedding.continuousOn_iff.mpr (cf.continuousOn.congr rel),?_,?_,?_⟩⟩
  · simpa [h.ne'] using both h h (out D (by simp)) b
  · simpa [show 2*r/D*(D/2) = r by field_simp] using both a (half_pos h) (hit (mem_singleton _)) b
  · intro p m y n
    rw [← emb.injective.eq_iff,rel p m,top y n]; simp [F]
  · intro p m q n l k
    have eq := Prod.mk.inj (show (p 1,p 2+D) = (q 1,q 2+D) from
      (rel p m).symm.trans ((congrArg e k).trans (rel q n)))
    ext i; fin_cases i; exacts [l,eq.1,add_right_cancel eq.2]
  intro x hx z
  have f : F (inlet D x (e z)) = e z := Prod.ext rfl (sub_add_cancel _ _)
  refine ⟨inlet D x (e z),⟨abs_le.mpr hx,?_⟩,rfl,?_⟩
  · change ‖F (inlet D x (e z))‖ = D
    rw [f]; exact mem_sphere_zero_iff_norm.mp (ran.subset (mem_range_self _))
  change invFun e (F (inlet D x (e z))) = z
  rw [f,leftInverse_invFun emb.injective z]

namespace Drum
variable (u : Drum R D r) (a : Pencil)

def point (p : Space) : Cylinder := (u.axis (p 0),a.angle (u.axis (p 0)) (u.turn p))

lemma continuous : ContinuousOn (u.point a) (barrel D) := by
  have c : Continuous (fun p : Space => u.axis (p 0)) := u.axis.continuous.comp (PiLp.continuous_apply _ _ _)
  exact c.continuousOn.prodMk (a.continuous.comp_continuousOn (c.continuousOn.prodMk u.cont))

lemma along (x) : u.axis x ∈ Icc (-(2*r)) (2*r) ↔ x ∈ Icc (-D) D := by
  rw [← show u.axis (-D) = -(2*r) from u.tip false,← show u.axis D = 2*r from u.tip true,mem_Icc,mem_Icc,
    u.axis.le_iff_le,u.axis.le_iff_le]

lemma coords : BijOn (u.point a) (barrel D) (Icc (-(2*r)) (2*r) ×ˢ univ) := by
  refine ⟨fun p hp => ⟨(u.along _).mpr (abs_le.mp hp.1),trivial⟩,?_,?_⟩
  · intro p m q n e
    obtain ⟨l,k⟩ := Prod.mk.inj e
    rw [l] at k
    exact u.inj p m q n (u.axis.injective l) ((a.bij _).1 k)
  rintro ⟨x,z⟩ ⟨k,_⟩
  obtain ⟨y,rfl⟩ := u.axis.surjective x
  obtain ⟨w,rfl⟩ := (a.bij (u.axis y)).2 z
  obtain ⟨p,m,h,l⟩ := u.full y ((u.along _).mp k) w
  exact ⟨p,m,by rw [point,h,l]⟩

#print axioms drum
#print axioms coords

end Drum
end Diao.Rack
end
