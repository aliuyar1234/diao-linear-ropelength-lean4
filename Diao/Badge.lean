module

public import Diao.Sense

/-!
At each window the abstract data are pairs of source points and names
on a parameter circle times a signed interval. They do not specify any
geometry. A realization uses one of four rotations per window.
-/

@[expose] public section

open Function
open Set hiding center

noncomputable section
namespace Diao

open Rack

abbrev Tag := Σ n, Cuff n
abbrev Roster := ℕ → Space → Tag → Prop
abbrev Pose := ℕ → Roll

def emboss (t : Tag) := (Stamp.plain t.1).patch.map t.2

def rowOf (q : Roster) (h : ℕ) (w : ℝ) (p : Pose) : Lineup where
  count := h
  width := w
  print j x y := ∃ t, q j x t ∧ y = (p j).flat (emboss t)

def contacts (q : Roster) (h : ℕ) := {x | ∃ j < h, ∃ t, q j x t}

theorem row_sources (q : Roster) (h w p) : (rowOf q h w p).sources = contacts q h := by
  ext x
  constructor
  · rintro ⟨j,hj,_,t,hit,_⟩; exact ⟨j,hj,t,hit⟩
  rintro ⟨j,hj,t,hit⟩; exact ⟨j,hj,_,t,hit,rfl⟩

theorem row_room (q : Roster) (H R : ℕ) (p : Pose) {h : ℕ} {w : ℝ}
    (size : h ≤ H+1) (lo : L R/4 ≤ w) (hi : w ≤ L R) :
    (rowOf q h w p).Room (1000*((H:ℝ)+2)*L R) (L R) := by
  refine ⟨lo,hi,?_⟩
  change 100*L R*(h:ℝ) ≤ 1000*((H:ℝ)+2)*L R/8
  have a : (h:ℝ) ≤ H+1 := by exact_mod_cast size
  have b : 0 ≤ L R := by unfold L; positivity
  linarith only [mul_le_mul_of_nonneg_left a b,b,mul_nonneg b (Nat.cast_nonneg (α := ℝ) H)]

theorem Ranking.orient {I : Type} {side : I → Gate} {h : Gate → ℕ} {j : I → ℕ}
    (rank : Ranking side h j) (out : Pose) (want : I → Roll) :
    ∃ f : Gate → Pose, f none = out ∧ ∀ i, side i ≠ none → f (side i) (j i) = want i := by
  have all (g : Gate) (k : ℕ) : ∃ a : Roll, ∀ i, side i = g → j i = k → a = want i := by
    by_cases lt : k < h g
    · obtain ⟨i,rfl,rfl⟩ := rank.full g k lt
      exact ⟨want i,fun l he eq => congrArg want (rank.unique _ _ he eq).symm⟩
    refine ⟨out k,?_⟩
    rintro i rfl rfl; exact (lt (rank.bound i)).elim
  choose f hf using all
  exact ⟨fun g => if g = none then out else f g,rfl,fun i ne => by
    dsimp only; rw [ite_eq_right ne]; exact hf _ _ _ rfl rfl⟩

namespace Roll

def tower (d p : Roll) : Roll := clockwise.after (d.rev.after p).rev

lemma tower_flat (d p : Roll) (z : Point) :
    d.flat (((tower d p).flat (flipX false z)).swap) = p.flat z := by
  have aux (r : Roll) : ((clockwise.after r.rev).flat (flipX false z)).swap = r.flat z := by
    rcases r with ⟨(_|_),(_|_)⟩ <;> simp [after,flat,rev,clockwise,signed,flipX]
  rw [tower,aux,after_flat,d.flat_rev]

end Roll

namespace Stamp

variable {n R : ℕ} (a d p : Roll) (i : Bool)

def straight (n : ℕ) (i : Bool) := face n ⟨false,true⟩ i 0

theorem cap_eq (z : Cuff n) :
    a.intoChild i ((straight n i).patch.map z) =
      (a.cap i).flat ((plain n).patch.map (rename ⟨false,true⟩ i 0 z)) := by
  rw [straight,apply_rename,Roll.cap_flat]; rfl

theorem tower_eq (k : Fin (n+1)) (z : Cuff n) :
    d.flat ((face n (d.tower p) false k).patch.map z).swap =
      p.flat ((plain n).patch.map (rename (d.tower p) false k z)) := by
  rw [apply_rename,Roll.tower_flat]

def channel (small : L (dim n) ≤ L R) : Patch n (2*L R) where
  map := ⟨fun x => mirrorY i ((d.rev.after p).flat ((plain n).patch.map x)), by
    unfold mirrorY signed; split <;> fun_prop⟩
  inj := (LeftInverse.injective (mirrorY_twice i)).comp
    ((d.rev.after p).flat_inj.comp (plain n).patch.inj)
  bound x := by
    have e (q : Point) : ‖mirrorY i q‖ = ‖q‖ := by simp [mirrorY,Prod.norm_def,abs_signed]
    simp only [ContinuousMap.coe_mk,e,Roll.flat_norm]
    exact ((plain n).patch.bound x).trans (mul_le_mul_of_nonneg_left small (by norm_num))
  gap j k ne := by
    simp only [ContinuousMap.coe_mk,mirrorY_dist,Roll.flat_dist]
    exact (plain n).patch.gap j k ne

theorem channel_start (small : L (dim n) ≤ L R) (z : Cuff n) :
    a.intoChild i ((channel d p i small).map z) =
      ((a.pass i).after (d.rev.after p)).flat ((plain n).patch.map z) := by
  rw [Roll.after_flat,Roll.pass_flat]; rfl

theorem channel_end (small : L (dim n) ≤ L R) (z : Cuff n) :
    d.flat (mirrorY i ((channel d p i small).map z)) = p.flat ((plain n).patch.map z) := by
  simp only [channel,ContinuousMap.coe_mk,mirrorY_twice,Roll.after_flat,Roll.flat_rev]

end Stamp

#print axioms Ranking.orient
#print axioms Stamp.cap_eq
#print axioms Stamp.tower_eq
#print axioms Stamp.channel_start
#print axioms Stamp.channel_end

end Diao
end
