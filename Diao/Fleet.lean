module

public import Diao.Sweeps

/-!
Simultaneous transfer, including both straight extensions. The separating
coordinate can change twice. The entire shells are apart even at different
axial levels; the estimate includes unmarked windows and unmarked gaps.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao

variable {I : Type} {D L X Y d e : ℝ} {a b : I → ℝ × ℝ} {z : I → ℝ}
  {n : I → ℕ} (P : ∀ i, Patch (n i) (2*L))

def convoy (D d e : ℝ) (a b : I → ℝ × ℝ) (z : I → ℝ) (p : Σ i, Course (n i)) :=
  (P p.1).sweep (Throw.path D a b z p.1) d e p.2

def leads (n : I → ℕ) : Set (Σ i, Course (n i)) := {p | p.2 ∈ runs (n p.1)}

namespace Throw

variable (h : Throw D L X Y a b z)

include h

theorem clear (hl : 1000 ≤ L) (d e) (i j) (ne : i ≠ j) (p q) :
    1 ≤ dist ((P i).sweep (path D a b z i) d e p) ((P j).sweep (path D a b z j) d e q) := by
  let s := mix d e p.2.2
  let t := mix d e q.2.2
  let u := (P i).map (p.1,p.2.1)
  let v := (P j).map (q.1,q.2.1)
  let x := path D a b z i s
  let y := path D a b z j t
  apply le_trans _ (level_lower (x+u) (y+v) s t)
  have tri := dist_triangle4 x (x+u) (y+v) y
  rw [dist_comm x (x+u),dist_self_add_left,dist_self_add_left] at tri
  have lo := h.separate i j ne s
  have hi := dist_triangle x y (path D a b z j s)
  have pace := h.pace j t s
  rw [abs_sub_comm] at pace
  have left : ‖u‖ ≤ 2*L := (P i).bound _
  have right : ‖v‖ ≤ 2*L := (P j).bound _
  linarith only [tri,lo,hi,pace,hl,left,right,le_max_left (dist (x+u) (y+v)) |s-t|,
    le_max_right (dist (x+u) (y+v)) |s-t|]

theorem envelope (de : d < e) {p} (hp : p ∈ range (convoy P D d e a b z)) :
    |p 0| ≤ X+2*L ∧ |p 1| ≤ Y+2*L ∧ p 2 ∈ Icc d e := by
  obtain ⟨⟨i,q⟩,rfl⟩ := hp
  let t := mix d e q.2.2
  obtain ⟨x,y⟩ := h.bounds i t
  have w := (P i).bound (q.1,q.2.1)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at w
  exact ⟨(abs_add_le _ _).trans (add_le_add x w.1),(abs_add_le _ _).trans (add_le_add y w.2),
    (mix_range de).subset (mem_range_self q.2.2)⟩

theorem embark (i) {t} (ht : mix d e t ≤ D) (x u) :
    convoy P D d e a b z ⟨i,x,u,t⟩ = atLevel (a i + (P i).map (x,u)) (mix d e t) := by
  simp only [convoy,Patch.sweep,h.early i ht]

theorem land (i) {t} (ht : 4*D ≤ mix d e t) (x u) :
    convoy P D d e a b z ⟨i,x,u,t⟩ = atLevel (b i + (P i).map (x,u)) (mix d e t) := by
  simp only [convoy,Patch.sweep,h.late i ht]

variable [Finite I]

theorem transfer (hl : 1000 ≤ L) (de : d < e) :
    IsClosedEmbedding (convoy P D d e a b z) ∧ Pipes (convoy P D d e a b z '' leads n) := by
  let _ : ∀ i, CompactSpace (Course (n i)) := fun i => by
    let _ : Fact (0 < Belt.period (n i)) := ⟨Belt.pos _⟩
    unfold Course Label; infer_instance
  have gap := h.clear P hl d e
  have emb (i) := (P i).embedded _ de (h.pace i)
  constructor
  · have c : Continuous (convoy P D d e a b z) := continuous_sigma_iff.mpr fun i => (emb i).continuous
    apply c.isClosedEmbedding
    rintro ⟨i,p⟩ ⟨j,q⟩ eq
    obtain rfl : i = j := by_contra fun ne => zero_lt_one.not_ge ((gap i j ne p q).trans_eq
      (dist_eq_zero.mpr eq))
    exact congrArg (Sigma.mk i) ((emb i).injective eq)
  have eq : convoy P D d e a b z '' leads n = ⋃ i, (P i).sweep (path D a b z i) d e '' runs (n i) := by
    ext x; constructor
    · rintro ⟨⟨i,p⟩,hp,rfl⟩; exact mem_iUnion.mpr ⟨i,p,hp,rfl⟩
    intro hx; obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hx; exact ⟨⟨i,p⟩,hp,rfl⟩
  rw [eq]
  refine Pipes.family (fun i => (P i).pipes _ de (h.pace i)) ?_
  rintro i j ne _ ⟨p,_,rfl⟩ _ ⟨q,_,rfl⟩
  exact le_trans (by norm_num) (gap i j ne p q)

end Throw

#print axioms Throw.clear
#print axioms Throw.envelope
#print axioms Throw.transfer

end Diao
end
