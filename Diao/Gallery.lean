module

public import Diao.Splice

/-!
Transport the full end section of the row, including the unmarked
points at nonzero depths. Only the centre marks need a metric gap.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao

variable {A : Type} [TopologicalSpace A] {S : Set A} {D : ℝ}

structure Ribbon (S : Set A) (D : ℝ) where
  point : C(A,ℝ × ℝ)
  inj : Injective point
  gap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/4 ≤ dist (point x) (point y)
  bound : ∀ x, |(point x).1| ≤ D ∧ |(point x).2| ≤ D

def Run.move (F : Motion) (g : Run S) : Run S where
  draw := F ∘ g.draw
  emb := F.toHomeomorph.isClosedEmbedding.comp g.emb
  pipe := by rw [image_comp]; exact .rigid F g.pipe

def mirrorX (b : Bool) : Motion := if b then AffineIsometryEquiv.refl _ _ else reflectX

def mirrorZ : Motion := (LinearIsometryEquiv.piLpCongrRight 2
  (fun i : Fin 3 => if i = 2 then LinearIsometryEquiv.neg ℝ else
    LinearIsometryEquiv.refl ℝ ℝ)).toAffineIsometryEquiv

lemma mirrorX_apply (b : Bool) (p : Space) : mirrorX b p = !₂[signed b (p 0),p 1,p 2] := by
  cases b <;> ext i <;> fin_cases i <;> rfl

lemma mirrorZ_apply (p : Space) : mirrorZ p = !₂[p 0,p 1,-p 2] := by
  ext i; fin_cases i <;> rfl

lemma signed_twice (b : Bool) (x : ℝ) : signed b (signed b x) = x := by cases b <;> simp [signed]

lemma parallel_x {x y : Space} (h : x 1 = y 1) (k : x 2 = y 2) : x ∈ LineThrough y ex := by
  refine ⟨x 0-y 0,?_⟩
  ext i; fin_cases i <;> simp [ex,EuclideanSpace.single,h,k]

lemma parallel_z {x y : Space} (h : x 0 = y 0) (k : x 1 = y 1) : x ∈ LineThrough y ez := by
  refine ⟨x 2-y 2,?_⟩
  ext i; fin_cases i <;> simp [ez,EuclideanSpace.single,h,k]

namespace Ribbon

variable (r : Ribbon S D)

abbrev y (x : A) := (r.point x).1
abbrev u (x : A) := (r.point x).2

def sign (b : Bool) : Ribbon S D where
  point := ⟨fun x => (r.y x,signed b (r.u x)),by
    unfold signed; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      unfold y u <;> fun_prop⟩
  inj := by
    intro x y e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    apply r.inj; apply Prod.ext p
    exact (signed_twice b _).symm.trans ((congrArg (signed b) q).trans (signed_twice b _))
  gap := by
    intro x hx y hy ne
    have h := r.gap _ hx _ hy ne
    simp only [ContinuousMap.coe_mk,Prod.dist_eq,Real.dist_eq,signed]
    split; exact h
    rw [neg_sub_neg,abs_sub_comm (r.u y)]; exact h
  bound x := ⟨(r.bound x).1, (abs_signed _ _).trans_le (r.bound x).2⟩

variable [CompactSpace A]

def follow {f : ℝ → ℝ} (hf : Ramp f) {l m : ℝ → ℝ} (cl : Continuous l) (cm : Continuous m)
    (lt : ∀ x, l (r.u x) < m (r.u x)) : Run S where
  draw q := stairs f (r.point q.1) (mix (l (r.u q.1)) (m (r.u q.1)) q.2)
  emb := by
    have cf : Continuous f := by
      apply LipschitzWith.continuous (K := 1)
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,abs_le]
      rcases le_total x y with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]; constructor <;> linarith [hf.x h,hf.z h]
      rw [abs_of_nonneg (sub_nonneg.mpr h)]; constructor <;> linarith [hf.x h,hf.z h]
    apply Continuous.isClosedEmbedding
    · apply (PiLp.continuous_toLp _ _).comp
      apply continuous_pi
      intro i; fin_cases i <;> simp [u,mix] <;> fun_prop
    rintro ⟨x,t⟩ ⟨y,v⟩ e
    obtain ⟨p,q⟩ := stairs_same e
    obtain rfl : x = y := r.inj p
    exact Prod.ext rfl (mix_inj (lt x) q)
  pipe := by
    apply Pipes.stairs (P := r.point '' S) hf
    · rintro _ ⟨p,hp,rfl⟩; exact ⟨_,mem_image_of_mem _ hp.1,mem_range_self _⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    exact r.gap x hx y hy fun e => ne (by rw [e])

theorem steps {f : ℝ → ℝ} (hf : Ramp f) {l m : ℝ → ℝ} (cl : Continuous l) (cm : Continuous m)
    (lt : ∀ x, l (r.u x) < m (r.u x)) :
    ∃ g : Run S, (∀ x, g.draw (x,0) = stairs f (r.point x) (l (r.u x))) ∧
      (∀ x, g.draw (x,1) = stairs f (r.point x) (m (r.u x))) ∧
      ∀ x t, ∃ s ∈ Icc (l (r.u x)) (m (r.u x)), g.draw (x,t) = stairs f (r.point x) s := by
  refine ⟨r.follow hf cl cm lt,?_,?_,?_⟩
  · intro x; simp [follow,mix]
  · intro x; simp [follow,mix]
  intro x t; exact ⟨_,(mix_range (lt x)).subset (mem_range_self t),rfl⟩

end Ribbon

#print axioms Ribbon.steps

end Diao
end
