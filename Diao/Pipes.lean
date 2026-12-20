module

public import Diao.Placement
public import Diao.Ramp

/-!
Local checks for a connector. The grammar bottoms out at speed-bounded
straight products, miters and staircases. Its derivations do not carry a
secant bound as a premise. A child needs a collar only on its facing end;
the output path may pass around the child on the other three sides.
-/

@[expose] public section

open Set Metric
open scoped InnerProductSpace

noncomputable section
namespace Diao

inductive Pipes : Set Space → Prop
  | straight {n : ℕ} {T : Set ℝ} {p : ℝ → Fin n → ℝ × ℝ} :
      (∀ s ∈ T, ∀ t ∈ T, ∀ i, dist (p s i) (p t i) ≤ 64*|s-t|) →
      (∀ t ∈ T, ∀ i j, i ≠ j → 1/2 ≤ dist (p t i) (p t j)) → Pipes (prism T p)
  | bent {n : ℕ} {p : Fin n → ℝ × ℝ} (T : Fin n → Set ℝ) :
      (∀ i j, i ≠ j → 1/2 ≤ dist (p i) (p j)) → Pipes (⋃ i, bend (p i) '' T i)
  | stairs {f} {P : Set (ℝ × ℝ)} {A : Set Space} :
      Ramp f → (∀ x ∈ A, ∃ p ∈ P, x ∈ range (Diao.stairs f p)) →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1/4 ≤ dist p q) → Pipes A
  | rigid {A} (F : Motion) : Pipes A → Pipes (F '' A)
  | join {A B P d} : Pipes A → Pipes B → Seam A B P d (1/130) → Pipes (A ∪ B)

variable {A B C P : Set Space} {δ c : ℝ} {e : Space} {d : Space → Space}

theorem Pipes.secants (p : Pipes A) : Secants A (1/100) (1/130) := by
  induction p with
  | straight speed sep => exact prism_secants speed sep
  | bent T sep => exact (miter_secants T sep).mono (by rfl) (by norm_num) (by norm_num)
  | stairs h marks sep => exact (h.secants marks sep).mono (by rfl) (by norm_num) (by norm_num)
  | rigid F _ ih => exact ih.rigid F
  | join _ _ s l r => exact l.union r (by norm_num) s

theorem Seam.extend (h : Seam A B P d δ)
    (near : ∀ x ∈ A, ∀ y ∈ C, dist x y < 2*δ → y ∈ B) : Seam A C P d δ := by
  refine ⟨h.unit,h.spacing,fun x hx y hy lt => h.left x hx y (near x hx y hy lt) lt,?_⟩
  intro y hy x hx lt
  exact h.right y (near x hx y hy (by rwa [dist_comm])) x hx lt

/-- A family of straight extensions in the half-space opposite the child.
`S` contains the only part of the connector `B` that can be within `2δ`
of the child strands `A`. A remote part can be on either side of the plane. -/
def Inlet (A B : Set Space) (e : Space) (c δ : ℝ) : Prop :=
  ∃ S P : Set Space,
    (∀ y ∈ B, y ∈ S ∨ ∀ x ∈ A, 2*δ ≤ dist x y) ∧
    (∀ y ∈ S, ⟪e,y⟫_ℝ ≤ c) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4*δ ≤ dist p q) ∧
    (∀ x ∈ A, ⟪e,x⟫_ℝ < c + 2*δ → ∃ p ∈ P, ⟪e,p⟫_ℝ = c ∧ x ∈ LineThrough p e) ∧
    (∀ y ∈ S, c - 2*δ < ⟪e,y⟫_ℝ → ∃ p ∈ P, ⟪e,p⟫_ℝ = c ∧ y ∈ LineThrough p e)

theorem Inlet.seam (h : Inlet A B e c δ) (he : ‖e‖ = 1) (ha : ∀ x ∈ A, c ≤ ⟪e,x⟫_ℝ) :
    ∃ P, Seam A B P (fun _ => e) δ := by
  obtain ⟨S,P,close,hs,spacing,left,right⟩ := h
  exact ⟨P,(Seam.of_plane e he c ha hs spacing left right).extend
    (fun x hx y hy lt => (close y hy).resolve_right fun h => lt.not_ge (h x hx))⟩

def ex : Space := EuclideanSpace.single 0 1

lemma unit_ex : ‖ex‖ = 1 := by simp [ex,EuclideanSpace.single,PiLp.norm_single]

lemma inner_ex (x : Space) : ⟪ex,x⟫_ℝ = x 0 := by simp [ex,EuclideanSpace.inner_single_left]

/-- This is the metric induction step. The same radius works at an
arbitrarily unbalanced off-center pair of interfaces. -/
theorem join_secants {G o r : ℝ} (small : r ≤ 1/130) (hr : r ≤ δ) (wide : δ ≤ G)
    (lo : ∀ x ∈ A, x 0 ≤ o-G) (hi : ∀ y ∈ B, o+G ≤ y 0)
    (left : Inlet A C (-ex) (-(o-G)) δ) (right : Inlet B C ex (o+G) δ)
    (ha : Secants A r r) (hb : Secants B r r) (route : Pipes C) :
    Secants (A ∪ B ∪ C) r r := by
  obtain ⟨P,hp⟩ := left.seam (by rw [norm_neg,unit_ex])
    (fun x hx => by rw [inner_neg_left,inner_ex]; exact neg_le_neg (lo _ hx))
  obtain ⟨Q,hq⟩ := right.seam unit_ex (fun y hy => by rw [inner_ex]; exact hi _ hy)
  have reach : Seam B (A ∪ C) Q (fun _ => ex) δ := by
    apply hq.extend
    rintro y hy x (hx|hx) lt
    · have b := PiLp.dist_apply_le y x 0
      rw [Real.dist_eq] at b
      linarith only [b,lt,hi _ hy,lo _ hx,wide,le_abs_self (y 0 - x 0)]
    exact hx
  have hc := route.secants.mono (by rfl) (by linarith : r ≤ 1/100) small
  have le : r ≤ 1 := by linarith
  rw [union_comm A B,union_assoc]
  exact hb.union (ha.union hc le (hp.mono hr)) le (reach.mono hr)

#print axioms Pipes.secants
#print axioms join_secants

end Diao
end
