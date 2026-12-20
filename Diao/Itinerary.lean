module

public import Diao.Gallery

/-!
Two output paths in gap-centred coordinates with the intended direction
to the right. In the second path we cut the horizontal leg at `c`. The
last two turns use reflected coordinates, restoring the transverse order.
-/

@[expose] public section

open Set Function
open scoped InnerProductSpace

noncomputable section
namespace Diao.Ribbon

variable {A : Type} [TopologicalSpace A] {S : Set A} {D a b h c : ℝ} (r : Ribbon S D)

variable [CompactSpace A]

theorem upstairs (ha : 0 ≤ a) (high : 51*D < h) (room : h+D < b) (hd : 1 ≤ D) :
    ∃ g : Run S, (∀ x, g.draw (x,0) = !₂[r.u x,r.y x,50*D]) ∧
      (∀ x, g.draw (x,1) = !₂[a+r.u x,r.y x,b]) ∧
      ∀ x t, let p := g.draw (x,t)
        p 1 = r.y x ∧ p 0 ∈ Icc (r.u x) (a+r.u x) ∧ p 2 ∈ Icc (50*D) b ∧
        (p 0 = r.u x ∨ h-r.u x ≤ p 2) ∧ (p 0 = a+r.u x ∨ p 2 ≤ h-r.u x) := by
  have f := (Ramp.plateau a).comp (Ramp.rise h)
  obtain ⟨g,l,k,run⟩ := r.steps f (l := fun u => 50*D+u) (m := fun u => b+a+u)
    (by fun_prop) (by fun_prop) (fun _ => by linarith)
  refine ⟨g,?_,?_,?_⟩
  · intro x
    have w := (abs_le.mp (r.bound x).2).2
    rw [l]; simp only [stairs,comp_apply,max_eq_left (by linarith : 50*D+r.u x-h ≤ 0),
      min_eq_left ha,zero_add,u,y,add_sub_cancel_right]
  · intro x
    have lo := (abs_le.mp (r.bound x).2).1
    have bound : a ≤ max 0 (b+a+r.u x-h) := le_max_of_le_right (by linarith)
    rw [k]; simp only [stairs,comp_apply,min_eq_right bound,u,y,add_sub_add_right_eq_sub,
      add_sub_cancel_right]
  intro x t
  obtain ⟨s,⟨lo,hi⟩,e⟩ := run x t
  rw [e]
  obtain ⟨hu,hv⟩ := abs_le.mp (r.bound x).2
  refine ⟨rfl,?_⟩
  let z := min (max 0 (s-h)) a
  change z+r.u x ∈ Icc _ _ ∧ s-(z+r.u x) ∈ Icc _ _ ∧ (z+r.u x = _ ∨ _ ≤ s-(z+r.u x)) ∧
    (z+r.u x = _ ∨ s-(z+r.u x) ≤ _)
  simp only [z,mem_Icc,max_def,min_def]
  split_ifs <;> grind

private theorem climb (hc : D+1 < c) (high : 51*D < h) :
    ∃ g : Run S, (∀ x, g.draw (x,0) = !₂[r.u x,r.y x,50*D]) ∧
      (∀ x, g.draw (x,1) = !₂[c,r.y x,h-r.u x]) ∧
      ∀ x t, let p := g.draw (x,t)
        p 1 = r.y x ∧ p 0 ∈ Icc (r.u x) c ∧ p 2 ∈ Icc (50*D) (h-r.u x) ∧
          (p 0 = r.u x ∨ p 2 = h-r.u x) := by
  obtain ⟨g,l,k,run⟩ := r.steps (Ramp.rise h) (l := fun u => 50*D+u) (m := fun u => c+h-u)
    (by fun_prop) (by fun_prop) (fun x => by linarith [(abs_le.mp (r.bound x).2).2])
  refine ⟨g,?_,?_,?_⟩
  · intro x
    have w := (abs_le.mp (r.bound x).2).2
    rw [l]; simp only [stairs,max_eq_left (by linarith : 50*D+r.u x-h ≤ 0),
      zero_add,u,y,add_sub_cancel_right]
  · intro x
    have w := (abs_le.mp (r.bound x).2).2
    rw [k]; ext i; fin_cases i <;> simp [stairs,max_eq_right (by linarith : 0 ≤ c+h-r.u x-h),u,y] <;> ring
  intro x t
  obtain ⟨s,⟨lo,hi⟩,e⟩ := run x t
  rw [e]
  have w := (abs_le.mp (r.bound x).2).2
  refine ⟨rfl,?_⟩
  change max 0 (s-h)+r.u x ∈ Icc _ _ ∧ s-(max 0 (s-h)+r.u x) ∈ Icc _ _ ∧
    (max 0 (s-h)+r.u x = _ ∨ s-(max 0 (s-h)+r.u x) = _)
  simp only [mem_Icc,max_def]
  split <;> grind

private theorem slope (a h : ℝ) : Ramp (fun s => max s (min (s+h) a)) := by
  refine ⟨fun _ _ l => max_le_max l (min_le_min (by linarith) le_rfl),?_⟩
  intro x y h
  simp only [max_def,min_def]; split_ifs <;> linarith

private theorem descend (hc : c+D+1 < a) (room : a+D+1 < b) (high : 0 < h) :
    ∃ g : Run S, (∀ x, g.draw (x,0) = !₂[c,r.y x,h-r.u x]) ∧
      (∀ x, g.draw (x,1) = !₂[b,r.y x,-r.u x]) ∧
      ∀ x t, let p := g.draw (x,t)
        p 1 = r.y x ∧ p 0 ∈ Icc c b ∧ p 2 ∈ Icc (-r.u x) (h-r.u x) ∧
        (a-r.u x ≤ p 0 ∨ p 2 = h-r.u x) ∧ (p 0 ≤ a-r.u x ∨ p 2 = -r.u x) := by
  obtain ⟨g,l,k,run⟩ := (r.sign false).steps (slope a h) (l := fun u => c-h-u)
    (m := fun u => b-u) (by fun_prop) (by fun_prop)
    (fun x => by linarith [(abs_le.mp (r.bound x).2).1,(abs_le.mp (r.bound x).2).2])
  refine ⟨g.move mirrorZ,?_,?_,?_⟩
  · intro x
    have w := (abs_le.mp (r.bound x).2).2
    change mirrorZ (g.draw (x,0)) = _
    rw [l,mirrorZ_apply]
    change !₂[max (c-h- -r.u x) (min (c-h- -r.u x+h) a)+ -r.u x,r.y x,
      -(c-h- -r.u x-(max (c-h- -r.u x) (min (c-h- -r.u x+h) a)+ -r.u x))] = _
    rw [min_eq_left (by linarith),max_eq_right (by linarith)]
    ext i; fin_cases i <;> simp <;> ring
  · intro x
    have w := (abs_le.mp (r.bound x).2).1
    change mirrorZ (g.draw (x,1)) = _
    rw [k,mirrorZ_apply]
    change !₂[max (b- -r.u x) (min (b- -r.u x+h) a)+ -r.u x,r.y x,
      -(b- -r.u x-(max (b- -r.u x) (min (b- -r.u x+h) a)+ -r.u x))] = _
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
    ext i; fin_cases i <;> simp
  intro x t
  obtain ⟨s,⟨lo,hi⟩,e⟩ := run x t
  simp only [Run.move,comp_apply,e,mirrorZ_apply]
  change c-h- -r.u x ≤ s at lo
  change s ≤ b- -r.u x at hi
  obtain ⟨hu,hv⟩ := abs_le.mp (r.bound x).2
  let z := max s (min (s+h) a)+ -r.u x
  refine ⟨rfl,?_⟩
  change z ∈ Icc c b ∧ -(s-z) ∈ Icc _ _ ∧ (_ ≤ z ∨ -(s-z) = _) ∧ (z ≤ _ ∨ -(s-z) = _)
  simp only [z,mem_Icc,max_def,min_def]
  split_ifs <;> grind

theorem sideways [T2Space A] (hc : D+1 < c) (ha : c+D+1 < a) (room : a+D+1 < b)
    (high : 51*D < h) (hd : 1 ≤ D) :
    ∃ g : Run S, (∀ x, g.draw (x,0) = !₂[r.u x,r.y x,50*D]) ∧
      (∀ x, g.draw (x,1) = !₂[b,r.y x,-r.u x]) ∧
      ∀ x t, let p := g.draw (x,t)
        p 1 = r.y x ∧ p 0 ∈ Icc (r.u x) b ∧ p 2 ∈ Icc (-r.u x) (h-r.u x) ∧
        ((p 0 = r.u x ∧ 50*D ≤ p 2) ∨ p 2 = h-r.u x ∨ a-r.u x ≤ p 0) ∧
        (p 0 ≤ a-r.u x ∨ p 2 = -r.u x) := by
  obtain ⟨f,l,k,run⟩ := r.climb hc high
  obtain ⟨g,m,n,walk⟩ := r.descend ha room (show 0 < h by linarith)
  have base (x t) (near : c-1 < f.draw (x,t) 0) : f.draw (x,t) 2 = h-r.u x :=
    (run x t).2.2.2.resolve_left (by linarith [(abs_le.mp (r.bound x).2).2])
  have top (x t) (near : g.draw (x,t) 0 < c+1) : g.draw (x,t) 2 = h-r.u x :=
    (walk x t).2.2.2.1.resolve_left (by linarith [(abs_le.mp (r.bound x).2).2])
  have mid : ∃ j : Run S, (∀ x, j.draw (x,0) = f.draw (x,0)) ∧ (∀ x, j.draw (x,1) = g.draw (x,1)) ∧
      ∀ x t, (∃ u, j.draw (x,t) = f.draw (x,u)) ∨ (∃ u, j.draw (x,t) = g.draw (x,u)) := by
    have left (p) : ⟪ex,f.draw p⟫_ℝ ≤ c ∧ (⟪ex,f.draw p⟫_ℝ = c ↔ p.2 = 1) := by
      obtain ⟨x,t⟩ := p
      rw [inner_ex]
      refine ⟨(run x t).2.1.2,?_,?_⟩
      · intro eq
        have e : f.draw (x,t) = f.draw (x,1) := by
          rw [k]; ext i; fin_cases i; exacts [eq,(run x t).1,base x t (by linarith)]
        exact (Prod.mk.inj (f.emb.injective e)).2
      intro e; change t = 1 at e; rw [e,k]; rfl
    have right (p) : c ≤ ⟪ex,g.draw p⟫_ℝ ∧ (⟪ex,g.draw p⟫_ℝ = c ↔ p.2 = 0) := by
      obtain ⟨x,t⟩ := p
      rw [inner_ex]
      refine ⟨(walk x t).2.1.1,?_,?_⟩
      · intro eq
        have e : g.draw (x,t) = g.draw (x,0) := by
          rw [m]; ext i; fin_cases i; exacts [eq,(walk x t).1,top x t (by linarith)]
        exact (Prod.mk.inj (g.emb.injective e)).2
      intro e; change t = 0 at e; rw [e,m]; rfl
    have gap (x) (hx : x ∈ S) (y) (hy : y ∈ S) (ne : x ≠ y) :
        1/4 ≤ dist (f.draw (x,1)) (f.draw (y,1)) := by
      refine (r.gap x hx y hy ne).trans ?_
      rw [Prod.dist_eq]
      refine max_le ((show dist (r.y x) (r.y y) ≤ _ from ?_)) ?_
      · have d := PiLp.dist_apply_le (f.draw (x,1)) (f.draw (y,1)) 1
        rw [k,k] at d ⊢; exact d
      have d := PiLp.dist_apply_le (f.draw (x,1)) (f.draw (y,1)) 2
      rw [k,k] at d ⊢
      change dist (h-r.u x) (h-r.u y) ≤ _ at d
      rwa [dist_sub_left] at d
    obtain ⟨j,jl,jr,jrun⟩ := f.splice g unit_ex left right (fun x => (k x).trans (m x).symm) gap
      (fun ⟨x,t⟩ q => by
        rw [inner_ex] at q; dsimp; rw [k]; exact parallel_x (run x t).1 (base x t q))
      (fun ⟨x,t⟩ q => by
        rw [inner_ex] at q; dsimp; rw [m]; exact parallel_x (walk x t).1 (top x t q))
    exact ⟨j,jl,jr,fun x t => (jrun x t).imp (fun ⟨u,e,_⟩ => ⟨u,e⟩) (fun ⟨u,e,_⟩ => ⟨u,e⟩)⟩
  obtain ⟨j,jl,jr,jrun⟩ := mid
  refine ⟨j,fun x => (jl x).trans (l x),fun x => (jr x).trans (n x),?_⟩
  intro x t
  obtain ⟨hu,hv⟩ := abs_le.mp (r.bound x).2
  rcases jrun x t with ⟨z,e⟩|⟨z,e⟩
  · rw [e]
    obtain ⟨y,⟨p,q⟩,⟨v,w⟩,eq⟩ := run x z
    exact ⟨y,⟨p,by linarith⟩,⟨by linarith,w⟩,eq.imp (fun s => ⟨s,v⟩) Or.inl,.inl (by linarith)⟩
  rw [e]
  obtain ⟨y,⟨p,q⟩,v,w,eq⟩ := walk x z
  exact ⟨y,⟨by linarith,q⟩,v,.inr w.symm,eq⟩

#print axioms upstairs
#print axioms sideways

end Diao.Ribbon
end
