module

public import Diao.Gates

/-!
Parallel levels of the carrier of a join. In the flat model move the
floor down, the roof up, and all side walls out by u. Keep the two end
planes and the tops fixed. This works for both signs of u, even at the
concave edges around the tower feet.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Rack

variable {R k : ℕ} {D u v : ℝ} (B : Rack R k D) (P : Ledger R k)

def footDist (j : Fin k) (p : Space) := ‖(p 0,p 1-B.site j)‖

def floorDist (D : ℝ) (p : Space) := ‖(p 1,p 2+D)‖

def plate (u : ℝ) := {p : Space | |p 0| ≤ D ∧ floorDist D p = D+u ∧
  (p 2 = u → ∀ j, P.split j = true → L R+u ≤ B.footDist j p)}

def wall (u : ℝ) := {p : Space | u ≤ p 2 ∧ p 2 ≤ 100*L R ∧
  ∃ j, P.split j = true ∧ B.footDist j p = L R+u}

def skin (u : ℝ) := B.plate P u ∪ B.wall P u

def relief (u : ℝ) := B.warp '' B.skin P u

lemma x_le (j : Fin k) (p : Space) : |p 0| ≤ B.footDist j p := le_max_left _ _

lemma y_le (j : Fin k) (p : Space) : |p 1-B.site j| ≤ B.footDist j p := le_max_right _ _

lemma z_le (D : ℝ) (p : Space) : p 2+D ≤ floorDist D p :=
  (le_abs_self _).trans (le_max_right _ _)

lemma distinct {p : Space} {i j : Fin k} (a : B.footDist i p ≤ 2*L R)
    (b : B.footDist j p ≤ 2*L R) : i = j := by
  by_contra ne
  have h := abs_sub_le (B.site i) (p 1) (B.site j)
  rw [abs_sub_comm (B.site i) (p 1)] at h
  linarith only [B.far ne,h,B.y_le i p,B.y_le j p,a,b,B.size]

lemma deck {p : Space} {j : Fin k} (a : B.footDist j p ≤ 2*L R) : |p 1| < D/2 := by
  linarith only [B.width j,a,B.y_le j p,B.size,B.room,abs_sub_abs_le_abs_sub (p 1) (B.site j)]

lemma pierce {p : Space} (hv : |v| ≤ L R/32)
    (a : p ∈ B.plate P u) (b : p ∈ B.wall P v) : u = v := by
  obtain ⟨lo,_,j,hj,e⟩ := b
  have small := B.deck (p := p) (j := j) (by linarith [B.size,(abs_le.mp hv).2])
  have height : p 2 = u := by
    have y := a.2.1
    rw [floorDist,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith [B.size,B.room,(abs_le.mp hv).1] : 0 ≤ p 2+D),
      max_eq_right (by linarith [B.size,B.room,(abs_le.mp hv).1])] at y
    linarith
  linarith [a.2.2 height j hj]

theorem levels {p : Space} (hu : |u| ≤ L R/32) (hv : |v| ≤ L R/32)
    (a : p ∈ B.skin P u) (b : p ∈ B.skin P v) : u = v := by
  rcases a with a|a <;> rcases b with b|b
  · exact add_left_cancel (a.2.1.symm.trans b.2.1)
  · exact B.pierce P hv a b
  · exact (B.pierce P hu b a).symm
  obtain ⟨_,_,i,_,e⟩ := a
  obtain ⟨_,_,j,_,f⟩ := b
  obtain rfl := B.distinct (p := p) (i := i) (j := j)
    (by linarith [B.size,(abs_le.mp hu).2]) (by linarith [B.size,(abs_le.mp hv).2])
  exact add_left_cancel (e.symm.trans f)

private lemma onRoof {p : Space} (h : |p 1| ≤ D) (z : p 2 = 0) : floorDist D p = D+0 := by
  rw [floorDist,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,z,zero_add,
    abs_of_nonneg ((abs_nonneg _).trans h),max_eq_right h,add_zero]

private lemma horizontal {p : Space} (hx : |p 0| ≤ D) (hy : |p 1| ≤ D) (hz : p 2 = 0)
    (lo : L R ≤ |p 0|) : p ∈ B.skin P 0 := by
  exact .inl ⟨hx,onRoof hy hz,fun _ j _ => (add_zero _).trans_le (lo.trans (B.x_le j p))⟩

private lemma bent_skin {j : Fin k} {p : Space} (hj : P.split j = true)
    (hy : |p 1-B.site j| < L R) (h : |p 0| ≤ D) (hz : p 2 ≤ 100*L R)
    (turn : |p 0| = L R ∧ 0 ≤ p 2 ∨ p 2 = 0 ∧ L R ≤ |p 0|) : p ∈ B.skin P 0 := by
  rcases turn with ⟨a,b⟩|⟨a,b⟩
  · right
    refine ⟨b,hz,j,hj,?_⟩
    rw [footDist,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,a,max_eq_left hy.le,add_zero]
  apply B.horizontal P h _ a b
  linarith only [B.width j,B.size,B.room,hy,abs_sub_abs_le_abs_sub (p 1) (B.site j)]

theorem carries : B.skeleton P ⊆ B.skin P 0 := by
  intro p hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hp
  have strip := B.strip P j hj
  unfold flat at hj
  split at hj
  next a =>
    have aux {n} {q : Space} (h : q ∈ B.bends j n) : q 0 ≤ D ∧ q 2 ≤ 100*L R ∧ 0 ≤ q 0 ∧
        (q 0 = L R ∧ 0 ≤ q 2 ∨ q 2 = 0 ∧ L R ≤ q 0) := by
      obtain ⟨i,_,b,c,d⟩ := mem_iUnion.mp h
      rw [add_zero] at d
      exact ⟨b,c,B.size.le.trans (d.elim (fun e => e.1.ge) And.right),d⟩
    apply B.bent_skin P a strip
    all_goals
      rcases hj with ⟨q,hq,rfl⟩|h
      · obtain ⟨l,u,t,r⟩ := aux hq
        simp only [show reflectX q 0 = -(q 0) from rfl,show reflectX q 2 = q 2 from rfl,abs_neg,
          abs_of_nonneg t]; assumption
      obtain ⟨l,u,t,r⟩ := aux h
      simp only [abs_of_nonneg t]; assumption
  next a =>
    obtain ⟨i,_,l,r,e⟩ := mem_iUnion.mp hj
    have w : |p 1| ≤ D := by
      linarith only [B.width j,B.size,B.room,strip,abs_sub_abs_le_abs_sub (p 1) (B.site j)]
    left
    refine ⟨abs_le.mpr ⟨l,r⟩,onRoof w e,?_⟩
    intro _ i hi
    by_contra lt
    have near : B.footDist i p ≤ 2*L R := by linarith [B.size]
    have ne : i ≠ j := by rintro rfl; exact a hi
    have gap := abs_sub_le (B.site i) (p 1) (B.site j)
    rw [abs_sub_comm (B.site i) (p 1)] at gap
    linarith only [B.far ne,B.y_le i p,near,strip,B.size,gap]

theorem contains : B.warp '' B.skeleton P ⊆ B.relief P 0 := image_mono (B.carries P)

theorem box {p : Space} (hu : |u| ≤ L R/32) (h : p ∈ B.relief P u) :
    |p 0| ≤ D ∧ |p 1| ≤ 2*D ∧ -(3*D) ≤ p 2 ∧ p 2 ≤ 100*L R := by
  obtain ⟨q,hq,rfl⟩ := h
  obtain ⟨lo,hi⟩ := abs_le.mp hu
  have h : |q 0| ≤ D ∧ |q 1| ≤ 2*D ∧ -(3*D) ≤ q 2 ∧ q 2 ≤ 100*L R := by
    rcases hq with ⟨a,b,_⟩|⟨l,r,i,_,c⟩
    · rw [floorDist,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at b
      obtain ⟨y,z⟩ := max_le_iff.mp b.le
      exact ⟨a,by linarith [B.room,B.size],by linarith [(abs_le.mp z).1,B.room,B.size],
        by linarith [(abs_le.mp z).2,B.size]⟩
    exact ⟨by linarith [B.x_le i q,B.room,B.size],by
      linarith [B.deck (p := q) (j := i) (by linarith [B.size]),B.endFace.pos],
      by linarith [B.size,B.room],r⟩
  have floor : Warp.up (L R) (B.roof (q 1)) (-(3*D)) = -(3*D) :=
    Warp.fixedZ B.size (by linarith [B.size,B.room,neg_le_abs (-(3*D))]) _
  have m := B.monotoneX (q 1) |>.monotone
  have n := B.monotoneZ (q 1) |>.monotone
  exact ⟨abs_le.mpr ⟨(B.staysNegD _).symm.trans_le (m (abs_le.mp h.1).1),
    (m (abs_le.mp h.1).2).trans_eq (B.staysD _)⟩,h.2.1,floor.symm.trans_le (n h.2.2.1),
    (n h.2.2.2).trans_eq (B.staysH _)⟩

#print axioms levels
#print axioms contains
#print axioms box

end Diao.Rack
end
