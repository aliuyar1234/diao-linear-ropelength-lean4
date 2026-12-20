module

public import Diao.Sleeve

/-!
Attach a family of converters to a body. The collar test concerns only
points of the body close to the relevant converter. Converters on
perpendicular faces need not lie in a common outer half-space.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao

variable {A B C : Set Space} {ι : Type*}

theorem Pipes.attach [Finite ι] (h : Pipes A) (P : ι → Set Space)
    (l : ∀ i, Pipes (P i)) (join : ∀ i, ∃ m d, Seam A (P i) m d (1/130))
    (far : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, 1 ≤ dist x y) :
    Pipes (A ∪ ⋃ i, P i) := by
  rw [← biUnion_univ]
  induction univ, finite_univ (α := ι) using Set.Finite.induction_on with
  | empty => simpa
  | @insert i s ne _ ih =>
    rw [biUnion_insert,union_left_comm]
    obtain ⟨m,d,test⟩ := join i
    refine .join (l i) ih (test.symm.extend ?_)
    rintro x hx y (hy|hy) lt
    · exact hy
    obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp hy
    linarith only [lt,far i j (fun e => ne (e ▸ hj)) x hx y hy]

lemma from_level (x : Space) : atLevel (x 0,x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

lemma parallel (F : Motion) (p : ℝ × ℝ) (z : ℝ) :
    F (atLevel p z) ∈ LineThrough (F (atLevel p 0)) (F.linearIsometryEquiv (EuclideanSpace.single 2 1)) ∧
      dist (F (atLevel p z)) (F (atLevel p 0)) = |z| := by
  let d : Space := EuclideanSpace.single 2 1
  have diff : atLevel p z - atLevel p 0 = z • d := by
    ext i; fin_cases i <;> simp [d,atLevel]
  constructor
  · refine ⟨z,?_⟩
    have eq : F (atLevel p z) - F (atLevel p 0) = F.linearIsometryEquiv (z • d) :=
      diff ▸ (F.map_vsub (atLevel p z) (atLevel p 0)).symm
    rw [map_smul] at eq
    exact (eq.symm ▸ add_sub_cancel (F (atLevel p 0)) (F (atLevel p z)) :
      F (atLevel p 0) + z • F.linearIsometryEquiv d = F (atLevel p z))
  rw [F.dist_map,dist_eq_norm,diff,norm_smul,Real.norm_eq_abs]
  simp [d,EuclideanSpace.single,PiLp.norm_single]

namespace Sleeve

open Rack Belt

variable {n : ℕ} {W V : Window n} {S : ℝ} (U : Sleeve S W V) (F : Motion)

def mount := F ∘ U.route

lemma embedded_mount : IsClosedEmbedding (U.mount F) :=
  F.toHomeomorph.isClosedEmbedding.comp U.embedded

lemma bound (hs : 0 < S) (p : Course n) : U.route p 2 ∈ Icc 0 (10*S) ∧
    (U.route p 2 = 0 ↔ p.2.2 = 0) ∧ (U.route p 2 = 10*S ↔ p.2.2 = 1) := by
  rw [(U.size p).2,depthAt]
  have pos : 0 < 10*S := by positivity
  refine ⟨⟨mul_nonneg pos.le p.2.2.property.1,mul_le_of_le_one_right pos.le p.2.2.property.2⟩,
    ⟨fun h => Subtype.ext ((mul_eq_zero.mp h).resolve_left pos.ne'),fun h => by simp [h]⟩,?_⟩
  exact ⟨fun h => Subtype.ext (mul_left_cancel₀ pos.ne' (h.trans (mul_one _).symm)),fun h => by simp [h]⟩

theorem contact (u : Depth) : range (fun x => U.mount F (x,u,0)) =
    (fun p => F (atLevel p 0)) '' W.face.sectionAt u := by
  rw [← image_image,← U.near,← range_comp']; rfl

theorem terminal (u : Depth) : range (fun x => U.mount F (x,u,1)) =
    (fun p => F (atLevel p (10*S))) '' V.face.sectionAt u := by
  rw [← image_image,← U.far,← range_comp']; rfl

theorem marks (i : Fin n) :
    U.mount F (label i,Rack.center,0) = F (atLevel (W.points i) 0) ∧
    U.mount F (label i,Rack.center,1) = F (atLevel (V.points i) (10*S)) :=
  ⟨congrArg F (U.enter i),congrArg F (U.leave i)⟩

theorem seam (hs : 1 ≤ S)
    (localTest : ∀ x ∈ A, ∀ y ∈ U.mount F '' runs n, dist x y < 1 →
      ∃ i t, t ≤ 0 ∧ x = F (atLevel (W.points i) t)) :
    ∃ m d, Seam A (U.mount F '' runs n) m d (1/130) := by
  let m := range (fun i => F (atLevel (W.points i) 0))
  let d := fun _ : Space => F.linearIsometryEquiv (EuclideanSpace.single 2 1)
  obtain ⟨r,_,_,early,_,tracks⟩ := U.strands
  have test (x) (hx : x ∈ A) (y) (hy : y ∈ U.mount F '' runs n) (lt : dist x y < 2*(1/130)) :
      (∃ p ∈ m, x ∈ LineThrough p (d p) ∧ dist x p ≤ dist x y) ∧
      (∃ p ∈ m, y ∈ LineThrough p (d p) ∧ dist y p ≤ dist x y) := by
    obtain ⟨i,t,ht,rfl⟩ := localTest x hx y hy (by linarith)
    rw [mount,image_comp,tracks] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    obtain ⟨j,s,⟨lo,_⟩,rfl⟩ := mem_iUnion.mp hz
    rw [F.dist_map] at lt ⊢
    dsimp only at lt ⊢
    have h := (le_max_right _ _).trans (level_lower (W.points i) (r s j) t s)
    rw [abs_of_nonpos (show t-s ≤ 0 by linarith)] at h
    have same := early s (by linarith)
    rw [same] at h ⊢
    exact ⟨⟨_,mem_range_self i,(parallel F (W.points i) t).1,
      (parallel F _ _).2.trans_le (by rw [abs_of_nonpos ht]; linarith)⟩,
      ⟨_,mem_range_self j,(parallel F (W.points j) s).1,
      (parallel F _ _).2.trans_le (by rw [abs_of_nonneg lo]; linarith)⟩⟩
  refine ⟨m,d,fun _ _ => ?_,?_,fun x hx y hy lt => (test x hx y hy lt).1,?_⟩
  · simp [d,EuclideanSpace.single,PiLp.norm_single]
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    rw [F.dist_map]
    exact le_trans (by norm_num : 4*(1/130:ℝ) ≤ 1/2)
      ((W.separation i j (fun e => ne (by rw [e]))).trans
        ((le_max_left _ _).trans (level_lower _ _ _ _)))
  intro y hy x hx lt
  rw [dist_comm] at lt ⊢
  exact (test x hx y hy lt).2

end Sleeve

#print axioms Pipes.attach
#print axioms Sleeve.contact
#print axioms Sleeve.seam

end Diao
end
