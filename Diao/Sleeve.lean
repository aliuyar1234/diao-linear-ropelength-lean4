module

public import Diao.Sockets

/-!
Use the same depth [-1,1] at both ends, including the conversion from
the large end to an individual window at the smaller child scale.
The two collar widths may differ by an unbounded factor.
-/

@[expose] public section

open Set hiding center
open Function Topology

noncomputable section
namespace Diao

open Rack Belt

variable {n : ℕ} {S : ℝ} {W V : Window n}

abbrev Label (n : ℕ) := AddCircle (period n)
abbrev Course (n : ℕ) := Label n × Depth × unitInterval

def label (i : Fin n) : Label n := (i.val:ℝ)
def runs (n : ℕ) := ⋃ i : Fin n, range (fun z : unitInterval => (label i,center,z))

def Window.points (W : Window n) := Square.marks W.S W.marks

theorem Window.large (W : Window n) : 1000 ≤ W.S := by
  have h : (1:ℝ) ≤ W.R := by exact_mod_cast W.face.positive
  linarith [W.face.room]

theorem Window.separation (W : Window n) (i j) (ne : i ≠ j) : 1/2 ≤ dist (W.points i) (W.points j) :=
  W.rows.separated W.face.pos (right_mem_Icc.mpr zero_le_one) i j ne

/-- The whole parametrization, even when zero, one or two marks leave
the direction of the intervening arcs ambiguous. -/
def Window.Reading (W : Window n) (p : Label n × Depth → ℝ × ℝ) :=
  ∀ x ∈ Ico 0 (period n), ∀ y ∈ Ico 0 (8*W.S), ∀ k : ℤ,
    abscissa W.S W.marks x = y + k*(8*W.S) →
    ∀ u : Depth, p (x,u) = Square.place W.S y (W.face.relief y + u)

structure Sleeve (S : ℝ) (W V : Window n) where
  route : Course n → Space
  embedded : IsClosedEmbedding route
  size : ∀ p, ‖(route p 0,route p 1)‖ ≤ 2*S ∧ route p 2 = depthAt S p.2.2
  near : ∀ u : Depth, range (fun x => route (x,u,0)) =
    (fun p => atLevel p 0) '' W.face.sectionAt u
  far : ∀ u : Depth, range (fun x => route (x,u,1)) =
    (fun p => atLevel p (10*S)) '' V.face.sectionAt u
  incoming : W.Reading (fun p => (route (p.1,p.2,0) 0,route (p.1,p.2,0) 1))
  outgoing : V.Reading (fun p => (route (p.1,p.2,1) 0,route (p.1,p.2,1) 1))
  enter : ∀ i, route (label i,center,0) = atLevel (W.points i) 0
  leave : ∀ i, route (label i,center,1) = atLevel (V.points i) (10*S)
  strands : ∃ r : ℝ → Fin n → ℝ × ℝ, (∀ i j t, i ≠ j → 1/2 ≤ dist (r t i) (r t j)) ∧
    (∀ t v i, dist (r t i) (r v i) ≤ 64*|t-v|) ∧ (∀ t ≤ 2*S, r t = W.points) ∧
    (∀ t ≥ 8*S, r t = V.points) ∧ route '' runs n = prism (Icc 0 (10*S)) r

namespace Sleeve

private def width (W V : Window n) (z : unitInterval) := (1-(z:ℝ))*W.S + (z:ℝ)*V.S

private lemma large (W V : Window n) (z : unitInterval) : 8 ≤ width W V z := by
  unfold width
  linarith only [mul_le_mul_of_nonneg_left W.large (sub_nonneg.mpr z.property.2),
    mul_le_mul_of_nonneg_left V.large z.property.1]

private def ratio (W V : Window n) (u : Depth) (z : unitInterval) : unitInterval :=
  ⟨1/2 + 4*(u:ℝ)/width W V z,by
    have h : 0 < width W V z := by linarith [large W V z]
    have lo := (le_div_iff₀ h).mpr
      (by linarith [u.property.1,large W V z] : -(1/2)*width W V z ≤ 4*(u:ℝ))
    have hi := (div_le_iff₀ h).mpr
      (by linarith [u.property.2,large W V z] : 4*(u:ℝ) ≤ 1/2*width W V z)
    constructor <;> linarith⟩

private lemma actual (W V : Window n) (u : Depth) (z : unitInterval) :
    depth (width W V z) (ratio W V u z) = (u:ℝ) := by
  have h : 0 < width W V z := by linarith [large W V z]
  simp only [depth,ratio,add_sub_cancel_left,div_mul_cancel₀ _ h.ne']
  ring

private lemma mid (W V : Window n) (z : unitInterval) : ratio W V center z = middle := by
  ext; simp [ratio,center,middle]

private def shrink (W V : Window n) (p : Course n) : Domain n :=
  (p.1,ratio W V p.2.1 p.2.2,p.2.2)

private theorem emb (W V : Window n) : IsClosedEmbedding (shrink W V) := by
  let _ : Fact (0 < period n) := ⟨pos n⟩
  have c : Continuous (shrink W V) := by
    refine continuous_fst.prodMk (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd.snd)
    exact continuous_const.add ((continuous_const.mul continuous_snd.fst.subtypeVal).div
      (by unfold width; fun_prop) (fun p => ne_of_gt (by linarith [large W V p.2.2])))
  apply c.isClosedEmbedding
  rintro ⟨x,u,z⟩ ⟨y,v,t⟩ e
  obtain ⟨rfl,a⟩ := Prod.mk.inj e
  obtain ⟨b,rfl⟩ := Prod.mk.inj a
  have same := congrArg (depth (width W V z)) b
  rw [actual,actual] at same
  rw [show u = v from Subtype.ext same]

private lemma label_band {f : Profile W.S W.marks} (i : Fin n) :
    band W.S W.marks f.value i.val middle = W.points i := by
  rw [band,f.agrees,(Belt.label _ _ i).1,show depth W.S middle = 0 by simp [depth,middle],add_zero]
  rfl

theorem exists_of_size (h : W.S ≤ S) (k : V.S ≤ S) : Nonempty (Sleeve S W V) := by
  obtain ⟨f,g,F,hf,hg,conv,_⟩ := W.connect V h k
  have hs : 0 < S := W.face.pos.trans_le h
  have a : depthAt S 0 = 0 := by simp [depthAt]
  have b : depthAt S 1 = 10*S := by simp [depthAt]
  have i0 := conv.start
  have i1 := conv.finish
  have early (x) (hx : x ∈ Ico 0 (period n)) (w) :
      F (x,w,0) = atLevel (band W.S W.marks f.value x w) 0 := by
    rw [i0 x hx w 0 (by linarith),a]
  have late (x) (hx : x ∈ Ico 0 (period n)) (w) :
      F (x,w,1) = atLevel (band V.S V.marks g.value x w) (10*S) := by
    rw [i1 x hx w 1 (by linarith),b]
  have index (i : Fin n) : (i.val:ℝ) ∈ Ico 0 (period n) :=
    ⟨by positivity,by exact_mod_cast i.isLt.trans_le (show n ≤ gaps n from le_max_right _ _)⟩
  refine ⟨F ∘ shrink W V,conv.embedded.comp (emb W V),fun p => conv.size _,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u
    have e := actual W V u 0
    simp [width] at e
    simpa only [e] using! Window.slice_eq hf (ratio W V u 0) (fun x hx => early x hx _)
  · intro u
    have e := actual W V u 1
    simp [width] at e
    simpa only [e] using! Window.slice_eq hg (ratio W V u 1) (fun x hx => late x hx _)
  · intro x hx y hy k eq u
    have e := actual W V u 0
    simp [width] at e
    simp only [comp_apply,shrink,early x hx,band,hf _ _ hy _ eq,eq,e,Square.period W.face.pos]
    rfl
  · intro x hx y hy k eq u
    have e := actual W V u 1
    simp [width] at e
    simp only [comp_apply,shrink,late x hx,band,hg _ _ hy _ eq,eq,e,Square.period V.face.pos]
    rfl
  · intro i
    simp only [comp_apply,shrink,label,mid,early _ (index i),label_band]
  · intro i
    simp only [comp_apply,shrink,label,mid,late _ (index i),label_band]
  obtain ⟨r,p,q,l,t,e⟩ := conv.traced
  refine ⟨r,p,q,l,t,?_⟩
  rw [image_comp,← e]
  suffices eq : shrink W V '' runs n = tracks n by rw [eq]
  simp only [runs,tracks,image_iUnion,← range_comp',shrink,mid,label]

variable (U : Sleeve S W V)

def trace := U.route '' runs n

theorem pipes : Pipes U.trace := by
  obtain ⟨r,h,vel,_,_,eq⟩ := U.strands
  rw [trace,eq]
  exact .straight (fun a _ b _ => vel a b) (fun x _ i j => h i j x)

end Sleeve

#print axioms Sleeve.exists_of_size
#print axioms Sleeve.pipes

end Diao
end
