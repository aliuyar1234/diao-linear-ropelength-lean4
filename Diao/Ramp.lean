module

public import Diao.Tracks

/-!
Follow a staircase in the xz plane. The longitudinal coordinate is
x+z. A transverse offset adds to x and subtracts from z, so it can be
read back without knowing the phase. A horizontal run between two
vertical ones can be arbitrarily short, even zero.
-/

@[expose] public section

open Set Function
open scoped InnerProductSpace

noncomputable section
namespace Diao

structure Ramp (f : ℝ → ℝ) : Prop where
  x : Monotone f
  z : Monotone (fun t => t - f t)

def stairs (f : ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) : Space := !₂[f t+p.2,p.1,t-(f t+p.2)]

lemma stairs_sum (f p t) : stairs f p t 0 + stairs f p t 2 = t := add_sub_cancel _ _

lemma stairs_same {f p q s t} (e : stairs f p s = stairs f q t) : p = q ∧ s = t := by
  have eq : s = t := by rw [← stairs_sum f p s,e,stairs_sum]
  subst t
  exact ⟨Prod.ext (congrArg (· 1) e) (add_left_cancel (congrArg (· 0) e)),rfl⟩

namespace Ramp

variable {f : ℝ → ℝ} (h : Ramp f)

theorem rise (b : ℝ) : Ramp (fun s => max 0 (s-b)) := by
  refine ⟨fun s t le => max_le_max le_rfl (by linarith),?_⟩
  intro s t le
  simp only [max_def]; split_ifs <;> linarith

theorem plateau (a : ℝ) : Ramp (fun s => min s a) := by
  refine ⟨fun _ _ le => min_le_min le le_rfl,?_⟩
  intro s t le
  simp only [min_def]; split_ifs <;> linarith

theorem comp {g : ℝ → ℝ} (a : Ramp f) (b : Ramp g) : Ramp (f ∘ g) := by
  refine ⟨a.x.comp b.x,?_⟩
  intro s t le
  simp only [comp_apply]
  linarith only [a.z (b.x le),b.z le]

include h

theorem lower (p q : ℝ × ℝ) (s t) : dist p q ≤ dist (stairs f p s) (stairs f q t) := by
  rw [Prod.dist_eq,Real.dist_eq p.2]
  have d := PiLp.dist_apply_le (stairs f p s) (stairs f q t)
  refine max_le (d 1) ?_
  have x := d 0
  have z := d 2
  change dist (f s+p.2) (f t+q.2) ≤ _ at x
  change dist (s-(f s+p.2)) (t-(f t+q.2)) ≤ _ at z
  rw [Real.dist_eq,abs_le] at x z
  rw [abs_le]
  rcases le_total s t with le|le
  · constructor <;> linarith only [x,z,h.x le,h.z le]
  constructor <;> linarith only [x,z,h.x le,h.z le]

theorem upper (p : ℝ × ℝ) (s t) : dist (stairs f p s) (stairs f p t) ≤ |s-t| := by
  apply (sq_le_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  change dist (f s+p.2) (f t+p.2) ^ 2 + dist p.1 p.1 ^ 2 +
    dist (s-(f s+p.2)) (t-(f t+p.2)) ^ 2 ≤ _
  simp only [dist_self,Real.dist_eq,sq_abs]
  have prod : 0 ≤ (f s - f t) * ((s - f s) - (t - f t)) := by
    rcases le_total s t with le|le
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.x le)) (sub_nonpos.mpr (h.z le))
    exact mul_nonneg (sub_nonneg.mpr (h.x le)) (sub_nonneg.mpr (h.z le))
  linarith only [prod]

theorem axis (p : ℝ × ℝ) : Axis (range (stairs f p)) (1/2) !₂[√2/2,0,√2/2] := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ge : 1 ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg 2)]
    linarith
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  have inn : ⟪(!₂[√2/2,0,√2/2] : Space),stairs f p s - stairs f p t⟫_ℝ = √2/2*(s-t) := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    simp [stairs]; ring
  rw [inn,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ √2/2)]
  exact mul_le_mul (by linarith) (h.upper p s t) dist_nonneg (by positivity)

theorem secants {A : Set Space} {P : Set (ℝ × ℝ)} {δ : ℝ}
    (marks : ∀ x ∈ A, ∃ p ∈ P, x ∈ range (stairs f p))
    (sep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → δ ≤ dist p q) : Secants A (1/2) δ := by
  have all : Secants (⋃ p : P, range (stairs f p)) (1/2) δ := by
    apply Secants.family
    · exact fun i _ _ => ⟨_,(h.axis i).mono inter_subset_left le_rfl⟩
    rintro i j ne _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    exact (sep _ i.property _ j.property (fun e => ne (Subtype.ext e))).trans (h.lower _ _ _ _)
  apply all.mono _ le_rfl le_rfl
  intro x hx
  obtain ⟨p,hp,e⟩ := marks x hx
  exact mem_iUnion.mpr ⟨⟨p,hp⟩,e⟩

end Ramp

#print axioms Ramp.secants

end Diao
end
