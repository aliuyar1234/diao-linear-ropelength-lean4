module

public import Diao.Dispatch

/-!
At the two child planes and the start of the outer route, recover the
terminal section of the entire assembly. We test the other parts of the
construction too, not only the transfer leading to the section.
-/

@[expose] public section

open Set hiding center
open Topology Function
open scoped InnerProductSpace

noncomputable section
namespace Diao

open Rack Gate

variable {D w G : ℝ} {g : Gate}

def ez : Space := EuclideanSpace.single 2 1

def bearing : Gate → Space
  | none => ez
  | some false => -ex
  | some true => ex

lemma bearing_unit (g) : ‖bearing g‖ = 1 := by
  rcases g with _|(_|_) <;> simp [bearing,ez,unit_ex,EuclideanSpace.single,PiLp.norm_single]

def limitAt (D G : ℝ) : Gate → ℝ
  | none => 50*D
  | some _ => G

lemma bearing_side (b : Bool) (x : Space) : ⟪bearing (some b),x⟫_ℝ = signed b (x 0) := by
  cases b <;> simp [bearing,signed,inner_ex]

lemma bearing_top (x : Space) : ⟪bearing none,x⟫_ℝ = x 2 := by
  simp [bearing,ez,EuclideanSpace.inner_single_left]

lemma plane_depth (D w G g q t) : ⟪bearing g,put D w g q t⟫_ℝ =
    limitAt D G g - bankLength D w G g + t := by
  rcases g with _|b
  · rw [bearing_top,top]; change 110*w+t = 50*D-(50*D-110*w)+t; ring
  rw [bearing_side,side]; change signed b (signed b _) = G-(G-11*D)+t
  cases b <;> simp [signed]

lemma along_plane (D w g q t s) : put D w g q t = put D w g q s + (t-s) • bearing g := by
  rcases g with _|(_|_) <;> ext i <;> fin_cases i
  all_goals simp [side,top,bearing,ex,ez,EuclideanSpace.single,signed]
  ring

namespace Avenue

variable (r : Avenue D w g)

def endAt (x : r.Ring) (u : Depth) := r.ride ((x,1),u)
def endMarks := (fun x => r.endAt x center) '' {x | r.lines x}

theorem end_depth (len : r.span = bankLength D w G g) (x u) :
    ⟪bearing g,r.endAt x u⟫_ℝ = limitAt D G g := by
  rw [endAt,r.one,plane_depth D w G,len]; ring

theorem end_spacing : ∀ p ∈ r.endMarks, ∀ q ∈ r.endMarks, p ≠ q → 1/2 ≤ dist p q := by
  rintro _ ⟨⟨i,x⟩,⟨j,e⟩,rfl⟩ _ ⟨⟨k,y⟩,⟨l,f⟩,rfl⟩ ne
  change Fin (r.n i) at j; change Fin (r.n k) at l
  change label j = x at e; change label l = y at f; subst x; subst y
  dsimp only at ne ⊢
  rcases eq_or_ne i k with rfl|diff
  · rw [endAt,endAt,r.one,r.one,put,put,AffineIsometryEquiv.dist_map]
    refine le_trans ?_ ((le_max_left _ _).trans (level_lower _ _ _ _))
    dsimp only [finish]
    rw [dist_add_left]
    exact (r.panels _).gap _ _ (fun h => ne (by rw [h]))
  rw [endAt,endAt,ride,ride,AffineIsometryEquiv.dist_map]
  exact le_trans (by norm_num : 1/2 ≤ (1:ℝ))
    (r.fits.clear r.panels r.large 0 r.span i k diff (label j,center,1) (label l,center,1))

theorem last (len : r.span = bankLength D w G g) {x u t}
    (near : limitAt D G g - 1 < ⟪bearing g,r.ride ((x,t),u)⟫_ℝ) :
    r.ride ((x,t),u) ∈ LineThrough (r.endAt x u) (bearing g) := by
  rw [r.position,plane_depth D w G,← len] at near
  refine ⟨mix 0 r.span t-r.span,?_⟩
  rw [endAt,r.one,r.stop x t u (by linarith [r.length,r.fits.depth])]
  exact (along_plane ..).symm

theorem limits (len : r.span = bankLength D w G g) (high : 1000*D ≤ G)
    (x) (hx : x ∈ range r.ride) :
    |x 0| ≤ G ∧ |x 1| ≤ 6*D ∧ -(6*D) ≤ x 2 ∧ x 2 ≤ 50*D ∧
    ∀ h, h ≠ g → ⟪bearing h,x⟫_ℝ ≤ limitAt D G h - 1 := by
  obtain ⟨⟨⟨p,t⟩,u⟩,rfl⟩ := hx
  obtain ⟨q,e,a,b,l⟩ := r.inside p t u
  obtain ⟨lo,hi⟩ := (mix_range r.pos).subset (mem_range_self t)
  replace hi := hi.trans_eq len
  have big := r.fits.depth
  rw [e]
  cases g with
  | none =>
    rw [top]; rw [bankLength] at hi
    change |q.2| ≤ _ ∧ |q.1| ≤ _ ∧ _ ≤ 110*w+_ ∧ 110*w+_ ≤ _ ∧ _
    refine ⟨by linarith,a,by linarith [r.large],by linarith,?_⟩
    rintro (_|s) ne; contradiction
    rw [bearing_side]; change signed s q.2 ≤ G-1
    linarith [le_abs_self (signed s q.2),abs_signed s q.2]
  | some c =>
    rw [side]; rw [bankLength] at hi
    change |signed c (11*D+mix 0 r.span t)| ≤ _ ∧ |q.1| ≤ _ ∧ _ ≤ q.2 ∧ q.2 ≤ _ ∧ _
    rw [abs_signed,abs_of_nonneg (by linarith : 0 ≤ 11*D+mix 0 r.span t)]
    refine ⟨by linarith,a,by linarith [(abs_le.mp b).1],by linarith [(abs_le.mp b).2],?_⟩
    rintro (_|s) ne
    · rw [bearing_top]; change q.2 ≤ 50*D-1; linarith [(abs_le.mp b).2]
    rw [bearing_side]; change signed s (signed c (11*D+mix 0 r.span t)) ≤ G-1
    cases c <;> cases s <;> simp [signed] at ne ⊢ <;> linarith

end Avenue

namespace Concourse

variable {X : Type} [TopologicalSpace X] {s : Gate → Set X} {K : Set X}
  {r : ∀ g, Avenue D w g} (c : Concourse s K r)
  (len : ∀ g, (r g).span = bankLength D w G g) (high : 1000*D ≤ G)

def wire := (fun x => c.mount.sew (x,center)) '' Flanges.extend s K

include len high

theorem bounds (x) (hx : x ∈ range c.mount.sew) :
    |x 0| ≤ G ∧ |x 1| ≤ 6*D ∧ -(6*D) ≤ x 2 ∧ x 2 ≤ 50*D := by
  rw [c.area] at hx
  rcases hx with h|h
  · obtain ⟨a,b,e,_⟩ := c.inside h
    have d := big r
    rw [abs_le] at e
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨a,b,e,f,_⟩ := (r i).limits (len i) high _ hi
  exact ⟨a,b,e,f⟩

theorem terminal {x} (h : x ∈ range c.mount.sew)
    (near : limitAt D G g - 1 < ⟪bearing g,x⟫_ℝ) : x ∈ range (r g).ride := by
  rw [c.area] at h
  rcases h with h|h
  · obtain ⟨a,_,b,_⟩ := c.inside h
    have d := big r
    cases g with
    | none => rw [bearing_top,limitAt] at near; linarith [le_abs_self (x 2)]
    | some i =>
      rw [bearing_side,limitAt] at near
      linarith [le_abs_self (signed i (x 0)),abs_signed i (x 0)]
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain rfl : g = i := by_contra fun ne => near.not_ge (((r i).limits (len i) high _ hi).2.2.2.2 g ne)
  exact hi

theorem end_set (g) : range c.mount.sew ∩ {x | ⟪bearing g,x⟫_ℝ = limitAt D G g} =
    range (uncurry (r g).endAt) := by
  ext x; constructor
  · rintro ⟨h,e⟩
    change ⟪_,x⟫_ℝ = _ at e
    obtain ⟨⟨⟨q,t⟩,u⟩,rfl⟩ := c.terminal len high (g := g) h (by linarith)
    rw [(r g).position,plane_depth D w G,← len] at e
    have one : t = 1 := mix_inj (r g).pos (by
      rw [show mix 0 (r g).span 1 = (r g).span by simp [mix]]; linarith)
    exact ⟨(q,u),by rw [one]; rfl⟩
  rintro ⟨⟨q,u⟩,rfl⟩
  rw [c.area]
  exact ⟨.inr (mem_iUnion.mpr ⟨g,mem_range_self ((q,1),u)⟩),(r g).end_depth (len g) q u⟩

theorem last_unit {x} (h : x ∈ c.wire) (near : limitAt D G g - 1 < ⟪bearing g,x⟫_ℝ) :
    ∃ p ∈ (r g).endMarks, ⟪bearing g,p⟫_ℝ = limitAt D G g ∧ x ∈ LineThrough p (bearing g) := by
  obtain ⟨a,ha,rfl⟩ := h
  dsimp only at near ⊢
  have m := c.terminal len high (mem_range_self (a,center)) near
  have wr : c.mount.sew (a,center) ∈ (r g).wire := by
    have h := c.trace.subset (mem_image_of_mem _ ha)
    rcases h with h|h
    · obtain ⟨p,_,e⟩ := h
      have both : c.mount.sew (a,center) ∈ range c.block ∩ range (r g).ride := ⟨⟨(p,center),e⟩,m⟩
      rw [contact (big r) c.inside (r g).outer] at both
      obtain ⟨q,_,eq⟩ := both
      dsimp only at eq
      rw [← eq,plane_depth D w G,← len] at near
      linarith [(r g).length,big r]
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain rfl : g = i := by_contra fun ne => near.not_ge
      (((r i).limits (len i) high _ ((r i).sub hi)).2.2.2.2 g ne)
    exact hi
  obtain ⟨⟨q,t⟩,hq,e⟩ := wr
  rw [← e] at near ⊢
  exact ⟨_,⟨q,hq,rfl⟩,(r g).end_depth (len g) q _,(r g).last (len g) near⟩

end Concourse

#print axioms Avenue.end_spacing
#print axioms Concourse.bounds
#print axioms Concourse.end_set
#print axioms Concourse.last_unit

end Diao
end
