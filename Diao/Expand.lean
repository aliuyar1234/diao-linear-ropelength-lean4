module

public import Diao.Ruler

/-!
The parallel levels are copies of the very same punctured annulus. The
maps agree even on edges and vertices, since all patches are moved by
one coordinate change. Expansion need not preserve a metric normal.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Rack

lemma ticks_iff {c r s : ℝ} {f : ℝ → ℝ} (h : StrictMono f)
    (left : f (c-r) = c-s) (right : f (c+r) = c+s) (x : ℝ) :
    (|f x-c| ≤ s ↔ |x-c| ≤ r) ∧ (s ≤ |f x-c| ↔ r ≤ |x-c|) := by
  have lo := h.le_iff_le (a := c-r) (b := x)
  have hi := h.le_iff_le (a := x) (b := c+r)
  have lo' := h.lt_iff_lt (a := c-r) (b := x)
  have hi' := h.lt_iff_lt (a := x) (b := c+r)
  rw [left] at lo lo'
  simp only [sub_le_iff_le_add] at lo
  simp only [sub_lt_iff_lt_add] at lo'
  rw [right] at hi hi'
  constructor
  · simp only [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,neg_add_eq_sub,add_comm s c,add_comm r c]
    exact and_congr lo hi
  rw [← not_lt,← not_lt (b := r)]
  simp only [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,neg_add_eq_sub,add_comm s c,add_comm r c]
  exact not_congr (and_congr lo' hi')

variable {R k : ℕ} {D u : ℝ} (B : Rack R k D) (P : Ledger R k)

lemma expandX (x : ℝ) (hx : 2*L R ≤ |x|) (u : ℝ) : B.xs.slide u x = x := by
  apply B.xs.fixed
  · rintro _ rfl; linarith [abs_sub_abs_le_abs_sub x (L R),abs_of_pos B.size]
  rintro _ rfl; linarith [abs_sub_abs_le_abs_sub x (-L R),abs_neg (L R),abs_of_pos B.size]

lemma expandZ (u : ℝ) : B.zs.slide u (100*L R) = 100*L R := by
  apply B.zs.fixed <;> rintro _ rfl <;> exact le_trans (by linarith [B.size,B.room]) (le_abs_self _)

lemma expand_foot (hu : |u| ≤ L R/32) (j : Fin k) (p : Space) :
    (L R+u ≤ B.footDist j (B.expand u p) ↔ L R ≤ B.footDist j p) ∧
    (B.footDist j (B.expand u p) = L R+u ↔ B.footDist j p = L R) := by
  have x := ticks_iff (c := 0) (r := L R) (s := L R+u) (B.xs.strict hu)
    (by rw [zero_sub,B.xs.sub (mem_singleton _),zero_sub]; ring)
    (by rw [zero_add,zero_add,B.xs.add (mem_singleton _)]) (p 0)
  simp only [sub_zero] at x
  have y := ticks_iff (c := B.site j) (r := L R) (s := L R+u) (B.ys.strict hu)
    (by rw [B.ys.sub (.inr ⟨j,rfl⟩)]; ring) (by rw [B.ys.add (.inr ⟨j,rfl⟩)]; ring) (p 1)
  have a : L R+u ≤ B.footDist j (B.expand u p) ↔ L R ≤ B.footDist j p := by
    simp only [footDist,Prod.norm_def,Real.norm_eq_abs,le_max_iff]
    exact or_congr x.2 y.2
  refine ⟨a,?_⟩
  rw [le_antisymm_iff,le_antisymm_iff (a := B.footDist j p),a]
  apply and_congr_left'
  simp only [footDist,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  exact and_congr x.1 y.1

lemma expand_floor (hu : |u| ≤ L R/32) (p : Space) :
    floorDist D (B.expand u p) = D+u ↔ floorDist D p = D := by
  have y := ticks_iff (c := 0) (r := D) (s := D+u) (B.ys.strict hu)
    (by rw [zero_sub,B.ys.sub (.inl rfl),zero_sub]; ring)
    (by rw [zero_add,zero_add,B.ys.add (.inl rfl)]) (p 1)
  simp only [sub_zero] at y
  have z := ticks_iff (c := -D) (r := D) (s := D+u) (B.zs.strict hu)
    (by rw [show -D-D = -2*D by ring,B.zs.sub (mem_singleton _)]; ring)
    (by rw [neg_add_cancel,B.zs.add (mem_singleton _)]; ring) (p 2)
  simp only [sub_neg_eq_add] at z
  simp only [le_antisymm_iff,floorDist,Prod.norm_def,Real.norm_eq_abs,max_le_iff,le_max_iff]
  exact and_congr (and_congr y.1 z.1) (or_congr y.2 z.2)

lemma expand_skin (hu : |u| ≤ L R/32) (p : Space) :
    B.expand u p ∈ B.skin P u ↔ p ∈ B.skin P 0 := by
  have hd : 2*L R ≤ |D| := by linarith [B.size,B.room,le_abs_self D]
  have x := (ticks_iff (c := 0) (r := D) (s := D) (B.xs.strict hu)
    (by rw [zero_sub,B.expandX _ (by rwa [abs_neg])]) (by rw [zero_add,B.expandX _ hd]) (p 0)).1
  simp only [sub_zero] at x
  have z : B.zs.slide u 0 = u := (B.zs.add (mem_singleton _) _).trans (zero_add u)
  have top := (B.zs.strict hu).le_iff_le (a := p 2) (b := 100*L R)
  have base := (B.zs.strict hu).le_iff_le (a := 0) (b := p 2)
  have roof := (B.zs.strict hu).injective.eq_iff (a := p 2) (b := 0)
  rw [B.expandZ] at top
  rw [z] at base roof
  simp only [skin,mem_union,plate,wall,mem_ofPred,add_zero,B.expand_floor hu,
    show B.expand u p 0 = B.xs.slide u (p 0) from rfl,
    show B.expand u p 2 = B.zs.slide u (p 2) from rfl,x,top,base,roof,
    fun j => (B.expand_foot hu j p).1,fun j => (B.expand_foot hu j p).2]

lemma relief_eq (hu : |u| ≤ L R/32) :
    (B.warp ∘ B.expand u) '' B.skin P 0 = B.relief P u := by
  have h : B.expand u ⁻¹' B.skin P u = B.skin P 0 := Set.ext (B.expand_skin P hu)
  rw [image_comp,← h,image_preimage_eq _ (B.expand_bij hu).2]; rfl

#print axioms expand_skin
#print axioms relief_eq

end Diao.Rack
end
