module

public import Diao.Joinder

/-!
Concatenation of rows of tracks. The time at which the two maps
are pasted is fixed on the parameter interval. In space the seam
is required to be a plane with straight approaches on both sides.
-/

@[expose] public section

open Set Function Topology
open scoped InnerProductSpace

noncomputable section
namespace Diao

variable {A : Type} [TopologicalSpace A] {S : Set A}

structure Run (S : Set A) where
  draw : A × unitInterval → Space
  emb : IsClosedEmbedding draw
  pipe : Pipes (draw '' (S ×ˢ univ))

namespace Run

variable (f g : Run S)

def marks (t : unitInterval) := (fun a => f.draw (a,t)) '' S

lemma spaced {c : ℝ} (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → c ≤ dist (f.draw (a,1)) (f.draw (b,1))) :
    ∀ p ∈ f.marks 1, ∀ q ∈ f.marks 1, p ≠ q → c ≤ dist p q := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ne
  exact h a ha b hb fun e => ne (by rw [e])

private def first (t : unitInterval) : unitInterval := ⟨t/2,by
  constructor <;> linarith [t.property.1,t.property.2]⟩

private def last (t : unitInterval) : unitInterval := ⟨(1+t)/2,by
  constructor <;> linarith [t.property.1,t.property.2]⟩

private def part : C((A × unitInterval) ⊕ (A × unitInterval),A × unitInterval) :=
  ⟨Sum.elim (Prod.map id first) (Prod.map id last),
   (continuous_id.prodMap (by unfold first; fun_prop : Continuous first)).sumElim
     (continuous_id.prodMap (by unfold last; fun_prop : Continuous last))⟩

private lemma cover : Surjective (part (A := A)) := by
  rintro ⟨x,t⟩
  rcases le_total (t:ℝ) (1/2) with h|h
  · refine ⟨.inl (x,⟨2*t,by constructor <;> linarith [t.property.1]⟩),Prod.ext rfl (Subtype.ext ?_)⟩
    change 2*(t:ℝ)/2 = _; ring
  refine ⟨.inr (x,⟨2*t-1,by constructor <;> linarith [t.property.2]⟩),Prod.ext rfl (Subtype.ext ?_)⟩
  change (1+(2*(t:ℝ)-1))/2 = _; ring

omit [TopologicalSpace A] in
private lemma across {x y : A} {t u} : (x,first t) = (y,last u) ↔ x = y ∧ t = 1 ∧ u = 0 := by
  constructor
  · rintro eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    have le : (t:ℝ)/2 = (1+u)/2 := congrArg Subtype.val b
    refine ⟨a,Subtype.ext ?_,Subtype.ext ?_⟩
    · change (t:ℝ) = 1; linarith [t.property.2,u.property.1]
    change (u:ℝ) = 0; linarith [t.property.2,u.property.1]
  rintro ⟨rfl,rfl,rfl⟩
  exact Prod.ext rfl (Subtype.ext (by simp [first,last]))

variable [CompactSpace A] [T2Space A]

theorem splice {e : Space} {c : ℝ} (he : ‖e‖ = 1)
    (left : ∀ p, ⟪e,f.draw p⟫_ℝ ≤ c ∧ (⟪e,f.draw p⟫_ℝ = c ↔ p.2 = 1))
    (right : ∀ p, c ≤ ⟪e,g.draw p⟫_ℝ ∧ (⟪e,g.draw p⟫_ℝ = c ↔ p.2 = 0))
    (matchUp : ∀ x, f.draw (x,1) = g.draw (x,0))
    (gap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/4 ≤ dist (f.draw (x,1)) (f.draw (y,1)))
    (before : ∀ p, c-1 < ⟪e,f.draw p⟫_ℝ → f.draw p ∈ LineThrough (f.draw (p.1,1)) e)
    (after : ∀ p, ⟪e,g.draw p⟫_ℝ < c+1 → g.draw p ∈ LineThrough (g.draw (p.1,0)) e) :
    ∃ h : Run S, (∀ x, h.draw (x,0) = f.draw (x,0)) ∧ (∀ x, h.draw (x,1) = g.draw (x,1)) ∧
      ∀ x t, (∃ u, h.draw (x,t) = f.draw (x,u) ∧ (u = 0 → t = 0)) ∨
        (∃ u, h.draw (x,t) = g.draw (x,u) ∧ (u = 1 → t = 1)) := by
  have lr (x y : A) (t u) : f.draw (x,t) = g.draw (y,u) ↔ (x,first t) = (y,last u) := by
    rw [across]
    constructor
    · intro eq
      have level := (left (x,t)).1.antisymm (eq.symm ▸ (right (y,u)).1)
      have v := (left (x,t)).2.mp level
      have w := (right (y,u)).2.mp (eq ▸ level)
      change t = 1 at v; change u = 0 at w
      subst t; subst u
      rw [matchUp] at eq
      exact ⟨(Prod.mk.inj (g.emb.injective eq)).1,rfl,rfl⟩
    rintro ⟨rfl,rfl,rfl⟩; exact matchUp _
  let a : C((A × unitInterval) ⊕ (A × unitInterval),Space) :=
    ⟨Sum.elim f.draw g.draw,f.emb.continuous.sumElim g.emb.continuous⟩
  have same (i j) : a i = a j ↔ part i = part j := by
    rcases i with ⟨x,t⟩|⟨x,t⟩ <;> rcases j with ⟨y,u⟩|⟨y,u⟩
    · have inj : Injective first := fun _ _ eq => Subtype.ext (by
        have d := congrArg Subtype.val eq; simp [first] at d; exact d)
      change f.draw (x,t) = f.draw (y,u) ↔ (x,first t) = (y,first u)
      rw [f.emb.injective.eq_iff,Prod.mk.injEq,Prod.mk.injEq,inj.eq_iff]
    · exact lr x y t u
    · exact eq_comm.trans ((lr y x u t).trans eq_comm)
    have inj : Injective last := fun _ _ eq => Subtype.ext (by
      have d := congrArg Subtype.val eq; simp [last] at d; exact d)
    change g.draw (x,t) = g.draw (y,u) ↔ (x,last t) = (y,last u)
    rw [g.emb.injective.eq_iff,Prod.mk.injEq,Prod.mk.injEq,inj.eq_iff]
  have hq := part.continuous.isClosedMap.isQuotientMap part.continuous (cover (A := A))
  have fact : FactorsThrough a part := fun i j => (same i j).mpr
  let F := hq.lift a fact
  have eq (z) : F (part z) = a z := DFunLike.congr_fun (hq.lift_comp a fact) z
  have l (x t) : F (x,first t) = f.draw (x,t) := eq (.inl (x,t))
  have r (x t) : F (x,last t) = g.draw (x,t) := eq (.inr (x,t))
  have emb : IsClosedEmbedding F := by
    apply F.continuous.isClosedEmbedding
    intro x y h
    obtain ⟨i,rfl⟩ := cover x; obtain ⟨j,rfl⟩ := cover y
    rw [eq,eq,same] at h; exact h
  have along (x : A) (t) : (∃ u, F (x,t) = f.draw (x,u) ∧ (u = 0 → t = 0)) ∨
      (∃ u, F (x,t) = g.draw (x,u) ∧ (u = 1 → t = 1)) := by
    obtain ⟨⟨y,u⟩|⟨y,u⟩,e⟩ := cover (x,t)
    · change (y,first u) = (x,t) at e; obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact .inl ⟨u,l y u,by rintro rfl; exact Subtype.ext (by simp [first])⟩
    change (y,last u) = (x,t) at e; obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact .inr ⟨u,r y u,by rintro rfl; exact Subtype.ext (by norm_num [last])⟩
  have wires : F '' (S ×ˢ univ) = f.draw '' (S ×ˢ univ) ∪ g.draw '' (S ×ˢ univ) := by
    ext y
    constructor
    · rintro ⟨⟨x,t⟩,⟨hx,_⟩,rfl⟩
      rcases along x t with ⟨u,e,_⟩|⟨u,e,_⟩
      · exact .inl ⟨(x,u),⟨hx,trivial⟩,e.symm⟩
      exact .inr ⟨(x,u),⟨hx,trivial⟩,e.symm⟩
    rintro (⟨⟨x,t⟩,⟨hx,_⟩,rfl⟩|⟨⟨x,t⟩,⟨hx,_⟩,rfl⟩)
    · exact ⟨(x,first t),⟨hx,trivial⟩,l x t⟩
    exact ⟨(x,last t),⟨hx,trivial⟩,r x t⟩
  have seam : Seam (g.draw '' (S ×ˢ univ)) (f.draw '' (S ×ˢ univ)) (f.marks 1) (fun _ => e) (1/130) := by
    apply Seam.of_plane _ he c
    · rintro _ ⟨p,_,rfl⟩; exact (right p).1
    · rintro _ ⟨p,_,rfl⟩; exact (left p).1
    · exact fun p hp q hq ne => le_trans (by norm_num) (f.spaced gap p hp q hq ne)
    · rintro _ ⟨p,hp,rfl⟩ h
      exact ⟨_,mem_image_of_mem _ hp.1,(left (p.1,1)).2.mpr rfl,by
        rw [matchUp]; exact after p (by linarith)⟩
    rintro _ ⟨p,hp,rfl⟩ h
    exact ⟨_,mem_image_of_mem _ hp.1,(left (p.1,1)).2.mpr rfl,before p (by linarith)⟩
  have wire : Pipes (F '' (S ×ˢ univ)) := by rw [wires]; exact .join f.pipe g.pipe seam.symm
  refine ⟨⟨F,emb,wire⟩,?_,?_,along⟩
  · intro x; exact (show F (x,0) = f.draw (x,0) by simpa [first] using l x 0)
  intro x; exact (show F (x,1) = g.draw (x,1) by simpa [last] using r x 1)

end Run

#print axioms Run.splice

end Diao
end
