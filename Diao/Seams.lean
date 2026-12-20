module

public import Diao.Secants

/-!
Gluing estimates for Proposition 5.1. No depth-dependent loss of either
constant. A port is a point of a transverse section with a prescribed
normal line. No distances to the *unmarked* parts of a rim are required.
-/

@[expose] public section

open Set Metric
open scoped InnerProductSpace

noncomputable section
namespace Diao

variable {A B P : Set Space} {a b δ r : ℝ} {e : Space}

theorem Axis.mono (ax : Axis A a e) (sub : B ⊆ A) (le : b ≤ a) : Axis B b e :=
  ⟨ax.1,fun _ hy _ hz => (mul_le_mul_of_nonneg_right le dist_nonneg).trans
    (ax.2 _ (sub hy) _ (sub hz))⟩

theorem Secants.mono (h : Secants A a δ) (sub : B ⊆ A) (le : b ≤ a) (hr : r ≤ δ) :
    Secants B b r := by
  intro x hx
  obtain ⟨e,ax⟩ := h x (sub hx)
  exact ⟨e,ax.mono (inter_subset_inter sub (ball_subset_ball hr)) le⟩

theorem Secants.family {ι : Type*} {S : ι → Set Space} (h : ∀ i, Secants (S i) a δ)
    (gap : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, δ ≤ dist x y) :
    Secants (⋃ i, S i) a δ := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨d,ax⟩ := h i x hi
  refine ⟨d,ax.mono ?_ le_rfl⟩
  rintro y ⟨hy,near⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  have eq : j = i := by_contra fun ne => (mem_ball.mp near).not_ge (gap j i ne y hj x hi)
  exact ⟨eq ▸ hj,near⟩

def LineThrough (p d : Space) : Set Space := range (fun t : ℝ => p + t • d)

lemma axis_line (p d : Space) (hd : ‖d‖ = 1) : Axis (LineThrough p d) 1 d := by
  refine ⟨hd,?_⟩
  rintro _ ⟨t,rfl⟩ _ ⟨s,rfl⟩
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,hd,Real.norm_eq_abs]
  simp

/-- On one side of a seam, the portion which a point on the *other*
side can see is straight through some mark. Separate patches may use
different axes. `P` may be empty when the two regions are far apart. -/
def NearMarks (A B P : Set Space) (d : Space → Space) (δ : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, dist x y < 2*δ →
    ∃ p ∈ P, x ∈ LineThrough p (d p) ∧ dist x p ≤ dist x y

structure Seam (A B P : Set Space) (d : Space → Space) (δ : ℝ) : Prop where
  unit : ∀ p ∈ P, ‖d p‖ = 1
  spacing : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4*δ ≤ dist p q
  left : NearMarks A B P d δ
  right : NearMarks B A P d δ

variable {d : Space → Space}

theorem Seam.symm (s : Seam A B P d δ) : Seam B A P d δ :=
  ⟨s.unit,s.spacing,s.right,s.left⟩

theorem Seam.far (h : ∀ x ∈ A, ∀ y ∈ B, 2*δ ≤ dist x y) :
    Seam A B ∅ (fun _ => 0) δ := by
  exact ⟨by simp,by simp,fun x hx y hy lt => (lt.not_ge (h x hx y hy)).elim,
    fun x hx y hy lt => (lt.not_ge ((h y hy x hx).trans_eq (dist_comm _ _))).elim⟩

theorem Seam.mono (s : Seam A B P d δ) (hr : r ≤ δ) : Seam A B P d r :=
  ⟨s.unit,fun p hp q hq ne => le_trans (by linarith) (s.spacing p hp q hq ne),
    fun x hx y hy lt => s.left x hx y hy (by linarith),
    fun x hx y hy lt => s.right x hx y hy (by linarith)⟩

/-- Depth is only needed on one side. In particular the other side can
wrap around the box. The inequality with `y` need only be checked within
the `2δ` neighborhood, not through the middle of a distant operation. -/
theorem NearMarks.of_depth (u : Space → ℝ)
    (sep : ∀ x ∈ A, ∀ y ∈ B, dist x y < 2*δ → u x ≤ dist x y)
    (straight : ∀ x ∈ A, u x < 2*δ →
      ∃ p ∈ P, x ∈ LineThrough p (d p) ∧ dist x p ≤ u x) : NearMarks A B P d δ := by
  intro x hx y hy lt
  have le := sep x hx y hy lt
  obtain ⟨p,hp,hz,h⟩ := straight x hx (le.trans_lt lt)
  exact ⟨p,hp,hz,h.trans le⟩

/-- Two half-spaces, with a normal collar of depth `2δ` on the first.
The second may be unbounded and has no regularity requirement. -/
theorem NearMarks.of_plane (e : Space) (h : ‖e‖ = 1) (c : ℝ)
    (inside : ∀ x ∈ A, c ≤ ⟪e,x⟫_ℝ)
    (opposite : ∀ y ∈ B, ⟪e,y⟫_ℝ ≤ c)
    (collar : ∀ x ∈ A, ⟪e,x⟫_ℝ < c + 2*δ →
      ∃ p ∈ P, ⟪e,p⟫_ℝ = c ∧ x ∈ LineThrough p e) : NearMarks A B P (fun _ => e) δ := by
  intro x hx y hy lt
  have bound := (abs_real_inner_le_norm e (x-y))
  rw [h,one_mul,← dist_eq_norm,inner_sub_right] at bound
  have le : |⟪e,x⟫_ℝ - c| ≤ dist x y := by
    rw [abs_of_nonneg (sub_nonneg.mpr (inside x hx))]
    exact (sub_le_sub_left (opposite y hy) _).trans ((le_abs_self _).trans bound)
  obtain ⟨p,hp,plane,⟨t,eq⟩⟩ := collar x hx (by linarith [le_abs_self (⟪e,x⟫_ℝ - c)])
  refine ⟨p,hp,⟨t,eq⟩,?_⟩
  rw [← eq,dist_eq_norm,add_sub_cancel_left,norm_smul,h,mul_one,Real.norm_eq_abs]
  simpa [← eq,inner_add_right,inner_smul_right,plane,real_inner_self_eq_norm_sq,h] using le

theorem Seam.of_plane (e : Space) (h : ‖e‖ = 1) (c : ℝ)
    (ha : ∀ x ∈ A, c ≤ ⟪e,x⟫_ℝ) (hb : ∀ y ∈ B, ⟪e,y⟫_ℝ ≤ c)
    (gap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4*δ ≤ dist p q)
    (left : ∀ x ∈ A, ⟪e,x⟫_ℝ < c + 2*δ → ∃ p ∈ P, ⟪e,p⟫_ℝ = c ∧ x ∈ LineThrough p e)
    (right : ∀ y ∈ B, c - 2*δ < ⟪e,y⟫_ℝ → ∃ p ∈ P, ⟪e,p⟫_ℝ = c ∧ y ∈ LineThrough p e) :
    Seam A B P (fun _ => e) δ := by
  have flip (p : Space) : LineThrough p (-e) = LineThrough p e := by
    ext x
    constructor <;> rintro ⟨t,rfl⟩ <;> exact ⟨-t,by simp⟩
  refine ⟨fun _ _ => h,gap,.of_plane e h c ha hb left,?_⟩
  have rev : NearMarks B A P (fun _ => -e) δ := by
    apply NearMarks.of_plane (-e) (by rwa [norm_neg]) (-c)
    · exact fun y hy => by rw [inner_neg_left]; exact neg_le_neg (hb y hy)
    · exact fun x hx => by rw [inner_neg_left]; exact neg_le_neg (ha x hx)
    intro y hy lt
    rw [inner_neg_left] at lt
    obtain ⟨p,hp,eq,line⟩ := right y hy (by linarith)
    exact ⟨p,hp,by rw [inner_neg_left,eq],by rwa [flip]⟩
  simpa only [NearMarks,flip] using rev

private theorem Seam.at_left (s : Seam A B P d δ) (h : Secants A a δ) (ha : a ≤ 1)
    (x : Space) (hx : x ∈ A) : ∃ e, Axis ((A ∪ B) ∩ ball x δ) a e := by
  by_cases meet : (B ∩ ball x δ).Nonempty
  · obtain ⟨y,hy,near⟩ := meet
    have hxy : dist x y < δ := by rw [dist_comm]; exact near
    have pos := dist_nonneg.trans_lt hxy
    obtain ⟨p,hp,_,le⟩ := s.left x hx y hy (by linarith)
    refine ⟨d p,(axis_line p (d p) (s.unit p hp)).mono ?_ ha⟩
    rintro z ⟨hz,close⟩
    have hzx := mem_ball.mp close
    have matchPort (q) (hq : q ∈ P) (hqz : dist z q < 2*δ) : q = p := by
      by_contra ne
      have hqp := dist_triangle4 q z x p
      rw [dist_comm q z] at hqp
      linarith only [hqp,hqz,hzx,le,hxy,s.spacing q hq p hp ne]
    rcases hz with hz|hz
    · have hzy : dist z y < 2*δ := by linarith only [dist_triangle z x y,hzx,hxy]
      obtain ⟨q,hq,line,h⟩ := s.left z hz y hy hzy
      rwa [matchPort q hq (h.trans_lt hzy)] at line
    obtain ⟨q,hq,line,h⟩ := s.right z hz x hx (by linarith)
    rwa [matchPort q hq (by linarith)] at line
  obtain ⟨e,ax⟩ := h x hx
  refine ⟨e,ax.mono ?_ le_rfl⟩
  rintro z ⟨hz,close⟩
  exact ⟨hz.resolve_right fun h => meet ⟨z,h,close⟩,close⟩

/-- In particular, there is no multiplication of either constant by a
factor less than one when passing from two children to the parent. -/
theorem Secants.union (h : Secants A a δ) (k : Secants B a δ) (ha : a ≤ 1)
    (s : Seam A B P d δ) : Secants (A ∪ B) a δ := by
  intro x hx
  rcases hx with hx|hx
  · exact s.at_left h ha x hx
  rw [union_comm]
  exact s.symm.at_left k ha x hx

#print axioms Seam.of_plane
#print axioms Secants.family
#print axioms Secants.union

end Diao
end
