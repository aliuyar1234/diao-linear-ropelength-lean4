module

public import Diao.Web

/-!
A square split by a diameter, with explicit coordinates at the two
endpoints. The perimeter coordinates also work on an empty square.
-/

@[expose] public section

open Set Topology Function Metric

noncomputable section
namespace Diao.Paint

open Diagram (Grid)

theorem perimeter {S : ℝ} (hs : 0 < S) (n : ℕ) :
    ∃ e : Label n → Grid, IsClosedEmbedding e ∧ range e = sphere 0 S ∧
      ∀ x : ℝ, e x = Square.place S (3*S + (8*S/Belt.period n)*x) 0 := by
  let p := Belt.period n
  have hp : 0 < p := Belt.pos n
  let _ : Fact (0 < Belt.period n) := ⟨hp⟩
  have m : |(0:ℝ)| ≤ S/4 := by simp; positivity
  let f := fun t : ℝ => Square.place S (3*S+(8*S/p)*t) 0
  have loop : Periodic f p := by
    intro t
    unfold f
    rw [mul_add,div_mul_cancel₀ _ hp.ne',← add_assoc]
    simpa using Square.period hs (3*S+(8*S/p)*t) 0 1
  have cf : Continuous f := Square.continuous hs (by fun_prop) continuous_const fun _ => m
  have ce : Continuous loop.lift := continuous_coinduced_dom.mpr cf
  refine ⟨_,ce.isClosedEmbedding ?_,?_,fun x => loop.lift_coe x⟩
  · intro u v eq
    obtain ⟨x,_,rfl⟩ := AddCircle.eq_coe_Ico u
    obtain ⟨y,_,rfl⟩ := AddCircle.eq_coe_Ico v
    rw [loop.lift_coe,loop.lift_coe] at eq
    unfold f at eq
    obtain ⟨_,k,h⟩ := (Square.identify hs m m).mp eq
    have e : y = x + k • p := by
      rw [zsmul_eq_mul]
      field_simp at h
      linarith
    rw [e,AddCircle.coe_add,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero,add_zero]
  ext x; rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico u
    rw [loop.lift_coe]; exact (Square.radius hs m _).trans (add_zero S)
  intro h
  obtain ⟨t,_,rfl⟩ := (Square.frame hs m x).mp (h.trans (add_zero _).symm)
  refine ⟨↑((t-3*S)/(8*S/p)),?_⟩
  rw [loop.lift_coe]; unfold f
  rw [mul_div_cancel₀ _ (by positivity : 8*S/p ≠ 0),add_sub_cancel]

abbrev square := closedBall (0:Grid) 4
abbrev frame := sphere (0:Grid) 4
abbrev strip := Icc (-4:ℝ) 4
abbrev chord := strip ×ˢ ({0} : Set ℝ)

theorem square_eq : square = strip ×ˢ strip := by
  ext x
  rw [mem_prod,mem_closedBall_zero_iff]
  simp [strip,Prod.norm_def,Real.norm_eq_abs,abs_le]

theorem border_eq : frontier square = frame := frontier_closedBall _ (by norm_num)

theorem two_ends : ∃ e : Label 2 → Grid, IsClosedEmbedding e ∧ range e = frame ∧
    e (label 0) = (4,0) ∧ e (label 1) = (-4,0) := by
  obtain ⟨e,he,r,eq⟩ := perimeter (by norm_num : (0:ℝ) < 4) 2
  have north := Square.straight (by norm_num : (0:ℝ) < 4) (x := 4) (u := 0)
    (by norm_num) (by norm_num)
  have k (i : Fin 2) : e (label i) = (Square.turn ^ ((1+2*i.val:ℤ))) (0,4) := by
    rw [label,eq,show Belt.period 2 = 2 by norm_num [Belt.period,Belt.gaps],
      show 3*4+8*4/2*(i.val:ℝ) = 4+↑(1+2*(i.val:ℤ))*(2*4) by push_cast; ring,
      Square.place_turn (by norm_num),north,sub_self,add_zero]
  refine ⟨e,he,r,?_,?_⟩ <;> rw [k] <;>
    norm_num [pow_succ,IsometryEquiv.mul_apply,Square.turn]

def half (b : Bool) := strip ×ˢ (if b then Icc 0 (4:ℝ) else Icc (-4) 0)

private theorem half_border (i) : (frame ∪ chord) ∩ half i = frontier (half i) := by
  have cl : IsClosed (half i) := by cases i <;> exact isClosed_Icc.prod isClosed_Icc
  rw [← border_eq,square_eq,frontier,(isClosed_Icc.prod isClosed_Icc).closure_eq,
    frontier,cl.closure_eq]
  ext x
  cases i <;> simp only [half,strip,chord,interior_prod_eq,interior_Icc,mem_inter_iff,mem_union,
    mem_sdiff,mem_prod,mem_Icc,mem_Ioo,mem_singleton_iff,ite_true,ite_false,Bool.false_eq_true] <;> grind

theorem chord_web : Web square (frame ∪ chord) half := by
  refine ⟨isCompact_closedBall _ _,?_,by rw [border_eq]; exact subset_union_left,?_,?_,
    half_border,?_,?_,?_⟩
  · rw [interior_closedBall _ (by norm_num)]; exact nonempty_ball.mpr (by norm_num)
  · rw [square_eq]; ext x
    simp only [mem_iUnion,Bool.exists_bool,half,strip,Bool.false_eq_true,ite_true,ite_false,
      mem_prod,mem_Icc]; grind
  · intro i
    refine ClosedCell.of_convex ?_ ?_ ?_
    · cases i <;> exact isCompact_Icc.prod isCompact_Icc
    · cases i <;> exact (convex_Icc _ _).prod (convex_Icc _ _)
    cases i
    · exact ⟨(0,-1),by rw [half,interior_prod_eq]; norm_num [strip]⟩
    exact ⟨(0,1),by rw [half,interior_prod_eq]; norm_num [strip]⟩
  · intro i j h x hx
    right
    cases i <;> cases j <;> simp only [half,strip,chord,mem_inter_iff,mem_prod,mem_Icc,
      ite_true,ite_false,Bool.false_eq_true,mem_singleton_iff] at hx ⊢ <;> grind
  · intro i j e
    change frontier (half i) = frontier (half j) at e
    have test (k) : (0,4) ∈ frontier (half k) ↔ k = true := by
      rw [← half_border]
      cases k <;> norm_num [half,strip,frame,chord,Prod.norm_def]
    exact Bool.eq_iff_iff.mpr ((test i).symm.trans (by rw [e,test]))
  intro i x hx
  refine ⟨{x},singleton_subset_iff.mpr hx,rfl,isPreconnected_singleton,x,rfl,?_⟩
  rw [border_eq]
  refine hx.1.resolve_right (fun m => hx.2 ((half_border i).subset ⟨hx.1,?_⟩))
  rcases x with ⟨x,y⟩
  obtain ⟨h,e⟩ := m
  change y = 0 at e
  cases i <;> exact ⟨h,by simp [e]⟩

#print axioms two_ends
#print axioms chord_web

end Diao.Paint
end
