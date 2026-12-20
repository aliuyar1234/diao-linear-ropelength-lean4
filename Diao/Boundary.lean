module

public import Diao.Launch

/-!
Boundary values, specified in advance of a realization. A pair records a
point in the common parameter space and its required image in the face.
Only pairs whose first point lies on a strand have a metric collar test.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

noncomputable section
namespace Diao

structure Boundary where
  normal : Space
  level : ℝ
  pair : Space → Space → Prop

def Boundary.section (P : Boundary) := {x | ∃ y, P.pair x y}

def Boundary.move (P : Boundary) (M : Motion) : Boundary where
  normal := M.linearIsometryEquiv P.normal
  level := P.level + ⟪M.linearIsometryEquiv P.normal,M 0⟫_ℝ
  pair x y := P.pair x (M.symm y)

structure Tile.Shows (X : Tile) (C : Set Space) (δ : ℝ) (P : Boundary) : Prop where
  values : ∀ x y, P.pair x y ↔ x ∈ X.src ∧ X.f x = y ∧ ⟪P.normal,y⟫_ℝ = P.level
  collar : ∀ y ∈ X.trace C, P.level - 2*δ < ⟪P.normal,y⟫_ℝ →
    ∃ x ∈ C, ∃ z, P.pair x z ∧ y ∈ LineThrough z P.normal

variable {X Y : Tile} {C : Set Space} {δ : ℝ} {P : Boundary}

theorem Boundary.offset (P : Boundary) (M : Motion) (x : Space) :
    ⟪(P.move M).normal,M x⟫_ℝ - (P.move M).level = ⟪P.normal,x⟫_ℝ - P.level := by
  have e : M.linearIsometryEquiv x = M x - M 0 := by
    simpa using M.map_vsub x 0
  have h := M.linearIsometryEquiv.inner_map_map P.normal x
  rw [e,inner_sub_right] at h
  dsimp only [move]
  linarith

theorem Tile.Shows.move (h : X.Shows C δ P) (M : Motion) : (X.move M).Shows C δ (P.move M) := by
  have matchAt (x y) : (P.move M).pair x (M y) ↔ P.pair x y := by
    simp only [Boundary.move,M.symm_apply_apply]
  constructor
  · intro x y
    obtain ⟨z,rfl⟩ := M.surjective y
    rw [matchAt,h.values]
    change _ ↔ x ∈ X.src ∧ M (X.f x) = M z ∧ _
    rw [M.injective.eq_iff,← sub_eq_zero (a := ⟪(P.move M).normal,M z⟫_ℝ),P.offset,sub_eq_zero]
  rw [Tile.move_trace]
  rintro _ ⟨y,hy,rfl⟩ near
  obtain ⟨x,hx,z,pair,t,rfl⟩ := h.collar y hy (by linarith only [near,P.offset M y])
  refine ⟨x,hx,M z,(matchAt x z).mpr pair,t,?_⟩
  change M z + t • M.linearIsometryEquiv P.normal = M (z + t • P.normal)
  rw [add_comm,add_comm z,← map_smul]
  exact (M.map_vadd z _).symm

/-- The front and its collar survive attaching any tile behind them.
There is no loss in the collar width. -/
theorem Tile.Shows.weld (h : Y.Shows C δ P) (hxy : X.Fits Y)
    (far : ∀ y ∈ X.target, ⟪P.normal,y⟫_ℝ ≤ P.level - 1) (small : δ ≤ 1/2) :
    (Tile.weld hxy).Shows C δ P := by
  constructor
  · intro x y
    rw [h.values]
    constructor
    · rintro ⟨hx,rfl,e⟩
      exact ⟨.inr hx,Tile.paste_right hxy hx,e⟩
    rintro ⟨hx,rfl,e⟩
    rcases hx with hx|hx
    · have eq : (Tile.weld hxy).f x = X.f x := Tile.paste_left _ _ hx
      rw [eq] at e
      linarith only [far _ (mem_image_of_mem _ hx),e]
    exact ⟨hx,(Tile.paste_right hxy hx).symm,e⟩
  rw [Tile.weld_trace]
  rintro y (hy|hy) near
  · linarith only [near,small,far _ (X.trace_sub C hy)]
  exact h.collar y hy near

#print axioms Tile.Shows.move
#print axioms Tile.Shows.weld

end Diao
end
