module

public import Diao.Unroll

/-!
Flatten a tower into the square annulus just inside its foot. The y
change has half the support radius so that it fixes all marks. The image
of the full skin is an ordinary cylinder with open squares removed.
-/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao

def Ruler.half {a : ℝ} (r : Ruler a) : Ruler (a/2) where
  pos := half_pos r.pos
  plus := r.plus
  minus := r.minus
  right := r.right
  left := r.left
  gap x hx y hy := (half_le_self r.pos.le).trans (r.gap x hx y hy)

namespace Rack

def aperture (R : ℕ) := L R - L R/64

def barrel (D : ℝ) := {p : Space | |p 0| ≤ D ∧ floorDist D p = D}

variable {R k : ℕ} {D z : ℝ} {p : Space} (B : Rack R k D) (P : Ledger R k)

def field := {p ∈ barrel D | p 2 = 0 → ∀ j, P.split j = true → aperture R ≤ B.footDist j p}

def drift (z : ℝ) := -(max z 0)/6400

def tuck (p : Space) : Space :=
  !₂[B.xs.slide (drift (p 2)) (p 0),B.ys.half.slide (drift (p 2)) (p 1),min (p 2) 0]

@[fun_prop] theorem tuck_cont : Continuous B.tuck := by
  have h : Continuous (fun p : Space => drift (p 2)) := by unfold drift; fun_prop
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact B.xs.continuous.comp (h.prodMk (PiLp.continuous_apply 2 _ 0))
  · exact B.ys.half.continuous.comp (h.prodMk (PiLp.continuous_apply 2 _ 1))
  exact (PiLp.continuous_apply 2 _ 2).min continuous_const

lemma fixed (h : p 2 ≤ 0) : B.tuck p = p := by
  have zero : drift (p 2) = 0 := by simp [drift,max_eq_right h]
  unfold tuck
  rw [zero]
  ext i; fin_cases i
  exacts [B.xs.zero _,B.ys.half.zero _,min_eq_left h]

lemma flat_top (hp : p ∈ B.plate P 0) : p 2 ≤ 0 := by
  linarith [hp.2.1,z_le D p]

lemma move_size (lo : 0 ≤ z) (hi : z ≤ 100*L R) : |drift z| ≤ L R/2/32 := by
  rw [drift,max_eq_left lo,abs_le]; constructor <;> linarith

lemma tuck_radius (lo : 0 ≤ p 2) (hi : p 2 ≤ 100*L R) (j : Fin k) :
    B.footDist j (B.tuck p) = L R + drift (p 2) ↔ B.footDist j p = L R := by
  let u := drift (p 2)
  have small : |u| ≤ L R/2/32 := move_size lo hi
  have x := ticks_iff (c := 0) (r := L R) (s := L R+u) (B.xs.strict (by linarith [B.size] : |u| ≤ _))
    (by rw [zero_sub,B.xs.sub (mem_singleton _),zero_sub]; ring)
    (by rw [zero_add,zero_add,B.xs.add (mem_singleton _)]) (p 0)
  simp only [sub_zero] at x
  have y := ticks_iff (c := B.site j) (r := L R) (s := L R+u) (B.ys.half.strict small)
    (by rw [B.ys.half.sub (.inr ⟨j,rfl⟩)]; ring) (by rw [B.ys.half.add (.inr ⟨j,rfl⟩)]; ring) (p 1)
  rw [le_antisymm_iff,le_antisymm_iff (a := B.footDist j p)]
  simp only [footDist,Prod.norm_def,Real.norm_eq_abs,max_le_iff,le_max_iff]
  exact and_congr (and_congr x.1 y.1) (or_congr x.2 y.2)

theorem tuck_hit (m : p ∈ B.wall P 0) :
    (B.tuck p) 2 = 0 ∧ ∃ j, P.split j = true ∧ B.footDist j p = L R ∧
      B.footDist j (B.tuck p) = L R - p 2/6400 := by
  obtain ⟨lo,hi,j,hj,e⟩ := m
  rw [add_zero] at e
  refine ⟨min_eq_right lo,j,hj,e,?_⟩
  rw [(B.tuck_radius lo hi j).mpr e,drift,max_eq_left lo,neg_div,sub_eq_add_neg]

lemma tuck_into : MapsTo B.tuck (B.skin P 0) (B.field P) := by
  rintro p (m|m)
  · rw [B.fixed (B.flat_top P m)]
    refine ⟨⟨m.1,by simpa using m.2.1⟩,fun z j hj => ?_⟩
    unfold aperture; linarith [B.size,m.2.2 z j hj]
  obtain ⟨z,j,_,_,e⟩ := B.tuck_hit P m
  have pos := B.endFace.pos
  have small : B.footDist j (B.tuck p) ≤ 2*L R := by linarith [B.size,m.1]
  have y : |B.tuck p 1| ≤ D := by linarith [B.deck small]
  refine ⟨⟨by linarith [B.x_le j (B.tuck p),B.room,B.size],?_⟩,?_⟩
  · rw [floorDist,z,zero_add,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pos,
      max_eq_right y]
  intro _ i _
  by_contra! lt
  unfold aperture at lt
  obtain rfl := B.distinct (i := i) (by linarith [B.size]) small
  linarith [m.2.1]

lemma tuck_onto : SurjOn B.tuck (B.skin P 0) (B.field P) := by
  rintro p ⟨⟨x,y⟩,edge⟩
  by_cases m : p ∈ B.plate P 0
  · exact ⟨p,.inl m,B.fixed (B.flat_top P m)⟩
  have bad : ¬ (p 2 = 0 → ∀ j, P.split j = true → L R ≤ B.footDist j p) := by
    intro h; exact m ⟨x,by rwa [add_zero],by simpa only [add_zero] using h⟩
  push Not at bad
  obtain ⟨zero,j,hj,lt⟩ := bad
  let z := 6400 * (L R - B.footDist j p)
  have lo : 0 ≤ z := by unfold z; linarith
  have hi : z ≤ 100 * L R := by
    have h := edge zero j hj; unfold aperture at h; unfold z; linarith
  obtain ⟨a,ha⟩ := B.xs.onto (drift z) (p 0)
  obtain ⟨b,hb⟩ := B.ys.half.onto (drift z) (p 1)
  let q : Space := !₂[a,b,z]
  have eq : B.tuck q = p := by
    ext i; fin_cases i
    exacts [ha,hb,(min_eq_right lo).trans zero.symm]
  refine ⟨q,.inr ⟨lo,hi,j,hj,?_⟩,eq⟩
  rw [add_zero,← B.tuck_radius lo hi j,eq]
  change _ = L R + drift z
  rw [drift,max_eq_left lo]; unfold z; ring

#print axioms tuck_into
#print axioms tuck_onto

end Rack
end Diao
end
