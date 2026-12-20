module

public import Diao.Bypass

/-!
Install every bypass alongside the central hub. The separation tests
concern the ranges at all depths, hence also the trace at depth zero.
-/

@[expose] public section

open Set hiding center
open Topology Function

noncomputable section
namespace Diao

open Rack Gate

variable {D w : ℝ} {I X J : Type} [TopologicalSpace X]

namespace Stand

variable (S : Stand D w I X) (p : J → Bypass D w)

abbrev Deck (X : Type) (p : J → Bypass D w) := X ⊕ Σ j, (p j).Strip

theorem compact [CompactSpace X] [Finite J] : CompactSpace (Deck X p) := by
  have : ∀ j, CompactSpace (p j).Strip := fun j => (p j).compact
  unfold Deck; infer_instance

def draw : Deck X p × Depth → Space :=
  (Sum.elim S.paint (fun x : Σ j, (p j).Strip × Depth => (p x.1).paint x.2)) ∘
    (Homeomorph.sumCongr (Homeomorph.refl _) Homeomorph.sigmaProdDistrib) ∘ Homeomorph.sumProdDistrib

def linework : Set (Deck X p) := {x | Sum.elim (fun x => x ∈ S.ink)
  (fun x : Σ j, (p j).Strip => x.2 ∈ (p x.1).ink) x}

theorem image_lines : (fun x => S.draw p (x,center)) '' S.linework p =
    S.wire ∪ ⋃ j, (p j).stand.wire := by
  ext y; constructor
  · rintro ⟨x,hx,rfl⟩
    rcases x with a|⟨j,b⟩
    · exact .inl ⟨a,hx,rfl⟩
    exact .inr (mem_iUnion.mpr ⟨j,b,hx,rfl⟩)
  rintro (⟨x,hx,rfl⟩|h)
  · exact ⟨.inl x,hx,rfl⟩
  obtain ⟨j,x,hx,rfl⟩ := mem_iUnion.mp h
  exact ⟨.inr ⟨j,x⟩,hx,rfl⟩

variable (narrow : ∀ x ∈ range S.paint, |x 1| ≤ 2*D) (step : Pitch w (fun j => (p j).y))

include narrow in
lemma away (j) {x y} (hx : x ∈ range S.paint) (hy : y ∈ range (p j).paint) : 1 ≤ dist x y := by
  have h := ((p j).bounds hy).1
  have u := PiLp.dist_apply_le x y 1
  rw [Real.dist_eq] at u
  have l := abs_sub_abs_le_abs_sub (p j).y (x 1)
  rw [abs_sub_comm] at l
  linarith only [l,u,h,abs_sub_le (x 1) (y 1) (p j).y,narrow _ hx,(p j).site.1,(p j).wide,(p j).large]

include step in
lemma apart {i j : J} (ne : i ≠ j) {x y} (hx : x ∈ range (p i).paint) (hy : y ∈ range (p j).paint) :
    1 ≤ dist x y := by
  have a := ((p i).bounds hx).1
  have b := ((p j).bounds hy).1
  have h := step i j ne
  rw [← Real.dist_eq] at a b h
  linarith only [dist_triangle4 (p i).y (x 1) (y 1) (p j).y,dist_comm (x 1) (p i).y,
    a,b,h,(p i).large,PiLp.dist_apply_le x y 1]

variable [CompactSpace X] [Finite J]

include narrow step in
theorem draw_embedded : IsClosedEmbedding (S.draw p) := by
  have : CompactSpace (Deck X p) := compact p
  have cont : Continuous (S.draw p) := (S.emb.continuous.sumElim
    (continuous_sigma_iff.mpr (fun j => (p j).embedded.continuous))).comp
    ((Homeomorph.sumCongr (Homeomorph.refl _) Homeomorph.sigmaProdDistrib).continuous.comp
      Homeomorph.sumProdDistrib.continuous)
  apply cont.isClosedEmbedding
  rintro ⟨x,u⟩ ⟨y,v⟩
  rcases x with x|⟨i,x⟩ <;> rcases y with y|⟨j,y⟩ <;> intro e
  · exact congrArg (Prod.map Sum.inl id) (S.emb.injective (a₁ := (x,u)) (a₂ := (y,v)) e)
  · have d := S.away p narrow j (mem_range_self (x,u)) (mem_range_self (y,v))
    exact (zero_lt_one.not_ge (d.trans_eq (dist_eq_zero.mpr e))).elim
  · have d := S.away p narrow i (mem_range_self (y,v)) (mem_range_self (x,u))
    exact (zero_lt_one.not_ge (d.trans_eq (dist_eq_zero.mpr e.symm))).elim
  obtain rfl : i = j := by_contra fun ne => zero_lt_one.not_ge
    ((apart p step ne (mem_range_self (x,u)) (mem_range_self (y,v))).trans_eq (dist_eq_zero.mpr e))
  exact congrArg (Prod.map (fun a => (Sum.inr ⟨i,a⟩ : Deck X p)) id)
    ((p i).embedded.injective (a₁ := (x,u)) (a₂ := (y,v)) e)

omit [CompactSpace X] in
lemma wire_sub : S.wire ⊆ range S.paint := by
  rintro _ ⟨x,_,rfl⟩; exact mem_range_self (x,center)

def together : Stand D w (I ⊕ J × Bool) (Deck X p) where
  port := Sum.elim S.port (fun q => (p q.1).endPort q.2)
  rim := Sum.elim (fun i => Sum.inl '' S.rim i)
    (fun q => (fun x => Sum.inr ⟨q.1,x⟩) '' (p q.1).stand.rim q.2)
  ink := S.linework p
  paint := S.draw p
  emb := S.draw_embedded p narrow step
  inside := by
    rintro _ ⟨⟨x,u⟩,rfl⟩
    rcases x with x|⟨i,x⟩
    · exact S.inside (mem_range_self (x,u))
    exact (p i).stand.inside (mem_range_self (x,u))
  pipes := by
    rw [S.image_lines]
    refine S.pipes.attach _ (fun j => (p j).stand.pipes) ?_ ?_
    · intro j
      refine ⟨_,_,Seam.far (fun x hx y hy => le_trans (by norm_num : 2*(1/130:ℝ) ≤ 1) ?_)⟩
      exact S.away p narrow j (S.wire_sub hx) ((p j).stand.wire_sub hy)
    exact fun i j ne _ hx _ hy => apart p step ne ((p i).stand.wire_sub hx) ((p j).stand.wire_sub hy)
  fit := by
    rintro (i|⟨j,b⟩) u <;> simp only [Sum.elim_inl,Sum.elim_inr,image_image]
    · exact S.fit i u
    exact (p j).stand.fit b u
  hits i t := by
    rw [S.image_lines]
    rcases i with i|⟨j,b⟩
    · exact .inl (S.hits i t)
    exact .inr (mem_iUnion.mpr ⟨j,(p j).stand.hits b t⟩)
  near g q t l a b h := by
    rw [S.image_lines] at h
    rcases h with h|h
    · obtain ⟨i,hi,r⟩ := S.near g q t l a b h
      exact ⟨.inl i,hi,r⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨i,hi,r⟩ := (p j).near a hj
    exact ⟨.inr (j,i),hi,r⟩

end Stand

#print axioms Stand.draw_embedded
#print axioms Stand.together

end Diao
end
