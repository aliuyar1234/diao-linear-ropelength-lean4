module

public import Diao.Roll

/-!
Return a join to the coordinates used by the packing induction. A roll
changes the transverse coordinates but neither the locations nor the
signs of the two child planes. The estimates use the initial δ throughout.
-/

public section

open Set
open scoped InnerProductSpace

noncomputable section
namespace Diao

variable {A B C : Set Space} {e : Space} {o G δ l : ℝ} {X Y Z : Tile}

theorem Inlet.axial (h : Inlet A B e l δ) (M : Motion) (fix : ∀ x, ⟪e,M x⟫_ℝ = ⟪e,x⟫_ℝ) :
    Inlet (M '' A) (M '' B) e l δ := by
  have fixed : M.linearIsometryEquiv e = e := by
    refine ext_inner_right ℝ fun x => ?_
    obtain ⟨y,rfl⟩ := M.linearIsometryEquiv.surjective x
    have eq : M.linearIsometryEquiv y = M y - M 0 := by simpa using M.map_vsub y 0
    rw [M.linearIsometryEquiv.inner_map_map,eq,inner_sub_right,fix,fix,inner_zero_right,sub_zero]
  have straight {x p : Space} (m : x ∈ LineThrough p e) : M x ∈ LineThrough (M p) e := by
    obtain ⟨t,rfl⟩ := m
    refine ⟨t,?_⟩
    dsimp only
    rw [add_comm,add_comm p]
    have eq : M (t • e + p) = M.linearIsometryEquiv (t • e) + M p := M.map_vadd _ _
    rw [eq,map_smul,fixed]
  obtain ⟨S,P,cover,low,gap,left,right⟩ := h
  refine ⟨M '' S,M '' P,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    rcases cover _ hy with a|a
    · exact .inl (mem_image_of_mem _ a)
    right
    rintro _ ⟨x,hx,rfl⟩; rw [M.dist_map]; exact a x hx
  · rintro _ ⟨x,hx,rfl⟩; rw [fix]; exact low _ hx
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    rw [M.dist_map]; exact gap x hx y hy (ne ∘ congrArg M)
  · rintro _ ⟨x,hx,rfl⟩ near
    rw [fix] at near
    obtain ⟨p,hp,eq,line⟩ := left _ hx near
    exact ⟨_,mem_image_of_mem M hp,(fix p).trans eq,straight line⟩
  rintro _ ⟨x,hx,rfl⟩ near
  rw [fix] at near
  obtain ⟨p,hp,eq,line⟩ := right _ hx near
  exact ⟨_,mem_image_of_mem M hp,(fix p).trans eq,straight line⟩

theorem Tile.move_back (X : Tile) (M : Motion) : (X.move M.symm).move M = X := by
  simp [Tile.move,Function.comp_def]

theorem Mounted.roll (a : Roll) (h : Mounted (X.move a.move.symm) (Y.move a.move.symm) Z C o G δ) :
    Mounted X Y (Z.move a.move) C o G δ := by
  have left := h.left.move a.move
  have right := h.right.move a.move
  rw [Tile.move_back] at left right
  refine ⟨left,right,?_,?_,?_⟩
  · rw [Tile.move_trace]; exact .rigid _ h.pipes
  · have low := h.neg.axial a.move (fun x => by rw [inner_neg_left,inner_neg_left,inner_ex,inner_ex,a.x])
    rwa [← Tile.move_trace,← Tile.move_trace,Tile.move_back] at low
  have high := h.pos.axial a.move (fun x => by rw [inner_ex,inner_ex,a.x])
  rwa [← Tile.move_trace,← Tile.move_trace,Tile.move_back] at high

theorem Tile.Shows.restore {P : Boundary} (a : Roll)
    (m : Mounted (X.move a.move.symm) (Y.move a.move.symm) Z C o G δ)
    (h : X.Fits Y)
    (t : (Tile.weld ((h.move a.move.symm).attach m.left m.right)).Shows C δ P) :
    (Tile.weld (h.attach (m.roll a).left (m.roll a).right)).Shows C δ (P.move a.move) := by
  have out := t.move a.move
  simp only [Tile.weld_move,Tile.move_back] at out
  exact out

#print axioms Inlet.axial
#print axioms Mounted.roll
#print axioms Tile.Shows.restore

end Diao
end
