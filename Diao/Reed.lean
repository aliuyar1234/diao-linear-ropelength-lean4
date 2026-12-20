module

public import Diao.Pencil

/-! Use four static matchings. In the middle we interpolate only
across through strands. Inside a hole the angular correspondence
is unconstrained except for its two horizontal edges. -/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Signals
open Plot (Pencil)
open Rack

variable {J : Type} [Finite J] {q R : ℕ} {D d r : ℝ} {P : Signals q J}
  (B : Rack R (2*Nat.card J+1) D)

structure Reed (P : Signals q J) (B : Rack R (2*Nat.card J+1) D) (d r : ℝ) extends Pencil where
  borders : ∀ x j c, y x (azimuth D (B.site (P.bin (.inr j)) + signed c (aperture R))) =
    P.mid (.inr j) + signed c d
  wires : ∀ x, |x| ≤ 3*r → ∀ b, 0 ≤ signed b x → ∀ t, ∀ a ∈ P.group b t,
    (P.flag t = true → r ≤ |x|) → y x (azimuth D (P.place B b t a)) = P.mid a.1+a.2*x

theorem build (cap : P.Capacity R) (h : P.Slim d r) : Nonempty (P.Reed B d r) := by
  have pos := h.pos
  have static (b : Bool) (s : ℝ) (l : 0 < s) (u : s ≤ 3*r) : ∃ a : Pencil,
      ∀ x t y z, P.Align B b d (signed b s) t y z → a.y x (azimuth D y) = z := by
    obtain ⟨e,z,o,m⟩ := align cap h (x := signed b s) (by rw [abs_signed,abs_of_pos l]; exact u)
      B (b := b) (by rw [signed_twice]; exact l)
    exact ⟨.const e z o,fun _ => m⟩
  obtain ⟨a,A⟩ := static false (3*r) (by positivity) le_rfl
  obtain ⟨b,L⟩ := static false r pos (by linarith)
  obtain ⟨c,M⟩ := static true r pos (by linarith)
  obtain ⟨e,E⟩ := static true (3*r) (by positivity) le_rfl
  let f := Pencil.blend (-(3*r)) (-r) a b
  let g := Pencil.blend r (3*r) c e
  let F := Pencil.blend (-r) r f g
  have l : -(3*r) < -r := by linarith
  have m : -r < r := by linarith
  have u : r < 3*r := by linarith
  refine ⟨⟨F,?_,?_⟩⟩
  · intro x j w
    apply Pencil.fixed <;> apply Pencil.fixed
    · exact A _ _ _ _ (.inl ⟨j,rfl,w,rfl,rfl⟩)
    · exact L _ _ _ _ (.inl ⟨j,rfl,w,rfl,rfl⟩)
    · exact M _ _ _ _ (.inl ⟨j,rfl,w,rfl,rfl⟩)
    exact E _ _ _ _ (.inl ⟨j,rfl,w,rfl,rfl⟩)
  intro x k i side t w hw more
  rw [abs_le] at k
  rcases le_or_gt x (-r) with low|low
  · obtain rfl : i = false := by cases i <;> simp [signed] at side ⊢; linarith
    unfold F; rw [Pencil.left m low]; unfold f
    apply Pencil.along l ⟨k.1,low⟩
    · exact A x t _ _ (.inr ⟨w,hw,rfl,rfl⟩)
    exact L x t _ _ (.inr ⟨w,hw,rfl,rfl⟩)
  rcases le_or_gt r x with hi|hi
  · obtain rfl : i = true := by cases i <;> simp [signed] at side ⊢; linarith
    unfold F; rw [Pencil.right m hi]; unfold g
    apply Pencil.along u ⟨hi,k.2⟩
    · exact M x t _ _ (.inr ⟨w,hw,rfl,rfl⟩)
    exact E x t _ _ (.inr ⟨w,hw,rfl,rfl⟩)
  have n : P.flag t = false := Bool.eq_false_iff.mpr fun v => (abs_lt.mpr ⟨low,hi⟩).not_ge (more v)
  have ends (j) : w ∈ P.group j t ∧ P.place B i t w = P.place B j t w :=
    ⟨(P.same_group n i j).subset hw,congrArg (B.atY t) (rank_same n w i j)⟩
  obtain ⟨lo,p⟩ := ends false
  obtain ⟨up,q⟩ := ends true
  unfold F
  apply Pencil.along m ⟨low.le,hi.le⟩
  · unfold f; rw [Pencil.right l low.le,p]; exact L x t _ _ (.inr ⟨w,lo,rfl,rfl⟩)
  unfold g; rw [Pencil.left u hi.le,q]; exact M x t _ _ (.inr ⟨w,up,rfl,rfl⟩)

#print axioms build

end Diao.Signals
end
