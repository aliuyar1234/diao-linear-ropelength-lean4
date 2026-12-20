module

public import Diao.Gasket

/-!
A bank of transfers in the actual frame of one gate. Time increases
away from the roof, so the two child rows are traversed backwards.
The data at the two lips include every label at *every* signed depth.
-/

@[expose] public section

open Set hiding center
open Function Topology

noncomputable section
namespace Diao

open Gate Rack

structure Avenue (D w : ℝ) (g : Gate) where
  I : Type
  finite : Finite I
  n : I → ℕ
  panels : ∀ i, Patch (n i) (2*w)
  a : I → ℝ × ℝ
  b : I → ℝ × ℝ
  z : I → ℝ
  span : ℝ
  length : 5*D ≤ span
  large : 1000 ≤ w
  wide : 1000*w ≤ D
  fits : Throw D w (5*D) (if g = none then D/8 else 5*D) a b z

namespace Avenue

attribute [instance] finite

variable {D w : ℝ} {g : Gate} (r : Avenue D w g)

abbrev Ring := Σ i, Label (r.n i)

instance compact : CompactSpace r.Ring := by
  let _ : ∀ i, CompactSpace (Label (r.n i)) := fun i => by
    let _ : Fact (0 < Belt.period (r.n i)) := ⟨Belt.pos _⟩
    unfold Label; infer_instance
  unfold Ring; infer_instance

def ride (x : (r.Ring × unitInterval) × Depth) :=
  frame D w g (convoy r.panels D 0 r.span r.a r.b r.z ⟨x.1.1.1,x.1.1.2,x.2,x.1.2⟩)

def lines (q : r.Ring) : Prop := q.2 ∈ range label

def wire := (fun p => r.ride (p,center)) '' {p | r.lines p.1}

def start (x : r.Ring) (u : Depth) := r.a x.1 + (r.panels x.1).map (x.2,u)

def finish (x : r.Ring) (u : Depth) := r.b x.1 + (r.panels x.1).map (x.2,u)

theorem position (x : r.Ring) (u : Depth) (t : unitInterval) :
    r.ride ((x,t),u) = put D w g (Throw.path D r.a r.b r.z x.1 (mix 0 r.span t) +
      (r.panels x.1).map (x.2,u)) (mix 0 r.span t) := rfl

theorem pos : 0 < r.span := by linarith [r.length,r.fits.depth]

lemma begin (x t u) (h : mix 0 r.span t ≤ D) :
    r.ride ((x,t),u) = put D w g (r.start x u) (mix 0 r.span t) := by
  rw [r.position,r.fits.early _ h]; rfl

lemma stop (x t u) (h : 4*D ≤ mix 0 r.span t) :
    r.ride ((x,t),u) = put D w g (r.finish x u) (mix 0 r.span t) := by
  rw [r.position,r.fits.late _ h]; rfl

lemma zero (x u) : r.ride ((x,0),u) = put D w g (r.start x u) 0 := by
  have e : mix 0 r.span 0 = 0 := by simp [mix]
  rw [r.begin _ _ _ (by linarith [r.fits.depth]),e]

lemma one (x u) : r.ride ((x,1),u) = put D w g (r.finish x u) r.span := by
  have e : mix 0 r.span 1 = r.span := by simp [mix]
  rw [r.stop _ _ _ (by linarith [r.length,r.fits.depth]),e]

theorem embedded : IsClosedEmbedding r.ride := by
  let f : (r.Ring × unitInterval) × Depth ≃ₜ Σ i, Course (r.n i) :=
    ((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl r.Ring).prodCongr
      (Homeomorph.prodComm _ _))).trans Homeomorph.sigmaProdDistrib
  exact (frame D w g).toHomeomorph.isClosedEmbedding.comp
    ((r.fits.transfer r.panels r.large r.pos).1.comp f.isClosedEmbedding)

theorem pipes : Pipes r.wire := by
  have e : r.wire = frame D w g '' (convoy r.panels D 0 r.span r.a r.b r.z '' leads r.n) := by
    rw [image_image]
    ext y; constructor
    · rintro ⟨⟨⟨i,x⟩,t⟩,⟨j,hj⟩,rfl⟩
      change Fin (r.n i) at j
      change label j = x at hj; subst x
      exact ⟨⟨i,label j,center,t⟩,mem_iUnion.mpr ⟨j,t,rfl⟩,rfl⟩
    rintro ⟨⟨i,q⟩,hq,rfl⟩
    obtain ⟨j,t,rfl⟩ := mem_iUnion.mp (show q ∈ runs (r.n i) from hq)
    exact ⟨(⟨i,label j⟩,t),⟨j,rfl⟩,rfl⟩
  rw [e]; exact .rigid _ (r.fits.transfer r.panels r.large r.pos).2

theorem inside (x t u) : ∃ q, r.ride ((x,t),u) = put D w g q (mix 0 r.span t) ∧
    |q.1| ≤ 6*D ∧ |q.2| ≤ 6*D ∧ lane (D/2) g q := by
  obtain ⟨a,b⟩ := r.fits.bounds x.1 (mix 0 r.span t)
  obtain ⟨l,h⟩ := (r.panels x.1).widths (x.2,u)
  rw [r.position]
  refine ⟨_,rfl,(abs_add_le _ _).trans (by linarith [r.wide,r.large]),(abs_add_le _ _).trans ?_,?_⟩
  · split at b <;> linarith [r.wide,r.large]
  intro eq
  rw [ite_eq_left eq] at b
  exact (abs_add_le _ _).trans (by linarith [r.wide,r.large])

theorem outer : Outside D w g (range r.ride) := by
  rintro _ ⟨⟨⟨x,t⟩,u⟩,rfl⟩
  obtain ⟨q,e,_,_,l⟩ := r.inside x t u
  exact ⟨q,_,l,((mix_range r.pos).subset (mem_range_self t)).1,e⟩

lemma sub : r.wire ⊆ range r.ride := by
  rintro _ ⟨p,_,rfl⟩; exact mem_range_self (p,center)

theorem early {q t} (l : t ≤ D) (h : put D w g q t ∈ r.wire) :
    ∃ x, r.lines x ∧ r.start x center = q := by
  obtain ⟨⟨x,v⟩,hx,e⟩ := h
  have sameT := (same ((r.position x center v).symm.trans e)).2
  exact ⟨x,hx,(same ((r.begin x v center (sameT.trans_le l)).symm.trans e)).1⟩

theorem first : Straight D w g r.wire := by
  intro q t h m
  obtain ⟨x,hx,rfl⟩ := r.early (h.le.trans r.fits.depth) m
  exact ⟨(x,0),hx,r.zero _ _⟩

theorem marks : lip D w g r.wire = (fun x => r.start x center) '' {x | r.lines x} := by
  ext q
  constructor
  · exact fun h => r.early (zero_le_one.trans r.fits.depth) h.2
  rintro ⟨x,hx,rfl⟩
  obtain ⟨p,e,_,_,l⟩ := r.inside x 0 center
  rw [r.zero] at e
  obtain rfl := (same e).1
  exact ⟨l.loosen (zero_le_one.trans r.fits.depth),⟨(x,0),hx,r.zero _ _⟩⟩

theorem spaced : Spaced (lip D w g r.wire) := by
  rw [r.marks]
  rintro _ ⟨⟨i,x⟩,⟨k,hk⟩,rfl⟩ _ ⟨⟨j,y⟩,⟨l,hl⟩,rfl⟩ ne
  change Fin (r.n i) at k
  change Fin (r.n j) at l
  change label k = x at hk; change label l = y at hl
  subst x; subst y
  dsimp only [start] at ne ⊢
  rcases eq_or_ne i j with rfl|diff
  · rw [dist_add_left]; exact (r.panels _).gap k l (fun a => ne (by rw [a]))
  have sp := r.fits.start i j diff
  have u := ((r.panels i).widths (label k,center)).1
  have v := ((r.panels j).widths (label l,center)).1
  rw [Prod.dist_eq,Real.dist_eq]
  refine le_trans ?_ (le_max_left _ _)
  simp only [Prod.fst_add]
  rw [abs_le] at u v
  rcases le_abs.mp sp with h|h
  · exact le_trans (by linarith [r.large]) (le_abs_self _)
  exact le_trans (by linarith [r.large]) (neg_le_abs _)

end Avenue

#print axioms Avenue.embedded
#print axioms Avenue.outer
#print axioms Avenue.first
#print axioms Avenue.spaced
#print axioms Avenue.pipes

end Diao
end
