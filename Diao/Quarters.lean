module

public import Diao.Division
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-! A closed annular sector is a cell. Its boundary consists of
the two end arcs and the extreme radii. -/

@[expose] public section

open Function Set Topology Metric

noncomputable section
namespace Diao.Paint
open Diagram (Grid)
open Plot (Phase DialSquare)

theorem ClosedCell.image {M : Set Grid} (c : ClosedCell M) {f : Grid → Grid}
    (cf : ContinuousOn f M) (hi : InjOn f M) :
    ClosedCell (f '' M) ∧ f '' frontier M = frontier (f '' M) := by
  have k := c.compact.image_of_continuousOn cf
  let e := c.compact.imageHomeomorph cf hi
  have h (x : Grid) (hx : x ∈ M) : f x ∈ interior (f '' M) ↔ x ∈ interior M := by
    have t := e.coe_apply_mem_interior_iff (E := Grid) (F := Grid) rfl ⟨x,hx⟩
    simpa only [e,IsCompact.imageHomeomorph_apply] using t
  have int : f '' interior M = interior (f '' M) := by
    refine subset_antisymm (image_subset_iff.mpr fun x hx => (h x (interior_subset hx)).mpr hx) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (show y ∈ f '' M from interior_subset hy)
    exact ⟨x,(h _ hx).mp hy,rfl⟩
  have edge : f '' frontier M = frontier (f '' M) := by
    rw [frontier,c.compact.isClosed.closure_eq,hi.image_sdiff,inter_eq_self_of_subset_right interior_subset,
      int,frontier,k.isClosed.closure_eq]
  refine ⟨⟨k,?_,?_,?_⟩,edge⟩
  · rw [← edge]
    exact c.jordan.image (cf.mono c.compact.isClosed.frontier_subset) (hi.mono c.compact.isClosed.frontier_subset)
  · rw [← int]; exact c.connected.image _ (cf.mono interior_subset)
  have sub := (show ContinuousOn f (closure (interior M)) by rwa [c.dense]).image_closure
  rw [int,c.dense] at sub
  exact subset_antisymm (closure_minimal interior_subset k.isClosed) sub

namespace Division
variable {Z : Set Phase} (d : Division Z) (u : DialSquare)

def P (r : ℝ) (z : Phase) := r • (u z).val

@[fun_prop] lemma cont : Continuous (fun x : ℝ × Phase => P u x.1 x.2) := by unfold P; fun_prop

lemma radius {r : ℝ} (h : 0 < r) (z) : ‖P u r z‖ = r := by
  rw [P,norm_smul,mem_sphere_zero_iff_norm.mp (u z).property,mul_one,Real.norm_eq_abs,abs_of_pos h]

lemma angle {p : Grid} {r : ℝ} (h : 0 < r) (e : ‖p‖ = r) : ∃ z, P u r z = p := by
  have n : r⁻¹ • p ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,e,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']
  obtain ⟨z,w⟩ := u.surjective ⟨_,n⟩
  exact ⟨z,by rw [P,w]; exact smul_inv_smul₀ h.ne' p⟩

lemma eq {r s : ℝ} {y z : Phase} (h : 0 < r) (k : 0 < s) (e : P u r y = P u s z) : r = s ∧ y = z := by
  obtain rfl : r = s := (radius u h y).symm.trans ((congrArg norm e).trans (radius u k z))
  exact ⟨rfl,u.injective (Subtype.ext (smul_right_injective Grid h.ne' e))⟩

abbrev band := Icc (1:ℝ) 2

lemma pos {t : ℝ} (h : t ∈ band) : 0 < t := one_pos.trans_le h.1

def net (u : DialSquare) (Z : Set Phase) :=
  {p | ∃ r ∈ band, ∃ z, P u r z = p ∧ (r = 1 ∨ r = 2 ∨ z ∈ Z)}

lemma net_iff {r} {z} (h : r ∈ band) : P u r z ∈ net u Z ↔ r = 1 ∨ r = 2 ∨ z ∈ Z := by
  refine ⟨?_,fun k => ⟨r,h,z,rfl,k⟩⟩
  rintro ⟨s,k,y,e,w⟩
  obtain ⟨rfl,rfl⟩ := eq u (pos k) (pos h) e
  exact w

def face (i : d.Index) := arc (d.a i) (d.b i)
def box (i : d.Index) := band ×ˢ Icc (d.a i) (d.b i)
def turn (p : Grid) := P u p.1 p.2
def sector (i : d.Index) := turn u '' d.box i

lemma sector_iff (i : d.Index) {r z} (h : r ∈ band) : P u r z ∈ d.sector u i ↔ z ∈ d.face i := by
  constructor
  · rintro ⟨x,k,e⟩
    exact ⟨_,k.2,(eq u (pos k.1) (pos h) e).2⟩
  rintro ⟨y,l,rfl⟩
  exact ⟨(r,y),⟨h,l⟩,rfl⟩

lemma cell (i : d.Index) : ClosedCell (d.sector u i) ∧ net u Z ∩ d.sector u i = frontier (d.sector u i) := by
  have m : ClosedCell (d.box i) := .of_convex (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (by
      rw [box,interior_prod_eq,interior_Icc,interior_Icc]
      exact (nonempty_Ioo.mpr (by norm_num)).prod (nonempty_Ioo.mpr (d.lt i)))
  have inj : InjOn (turn u) (d.box i) := by
    intro x hx y hy e
    have h := eq u (pos hx.1) (pos hy.1) e
    exact Prod.ext h.1 (AddCircle.injOn_coe_Ico 1 _ ⟨hx.2.1,hx.2.2.trans_lt (d.span i)⟩
      ⟨hy.2.1,hy.2.2.trans_lt (d.span i)⟩ h.2)
  obtain ⟨c,f⟩ := m.image (f := turn u) (by unfold turn P; fun_prop) inj
  have in_box (x) (hx : x ∈ d.box i) : turn u x ∈ net u Z ↔ x ∈ frontier (d.box i) := by
    rw [turn,net_iff u hx.1,d.ends i x.2 hx.2,m.compact.isClosed.frontier_eq,mem_sdiff,and_iff_right hx,
      box,interior_prod_eq,interior_Icc,interior_Icc,mem_prod,mem_Ioo,mem_Ioo]
    have := hx.1.1
    have := hx.1.2
    have := hx.2.1
    have := hx.2.2
    grind
  refine ⟨c,?_⟩
  rw [sector,← f]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨h,x,k,rfl⟩; exact ⟨x,(in_box x k).mp h,rfl⟩
  rintro _ ⟨x,h,rfl⟩
  have k := m.compact.isClosed.frontier_subset h
  exact ⟨(in_box x k).mpr h,_,k,rfl⟩

#print axioms cell

end Division
end Diao.Paint
end
