module

public import Diao.Sparse
public import Diao.Euler
public import Diao.Cut

/-!
A weighted simple cycle separator, including zero total weight. Weights
are assigned to vertices. `load` counts strict sides before the detours.
-/

@[expose] public section

open Function Set Real
open scoped Classical

noncomputable section
namespace Diao.Mesh

variable {V F : Type} {M : Mesh V F} {t : F → Bit}

def bit (b : Bool) : Bit := if b then 1 else 0

def side (M : Mesh V F) (t : F → Bit) (x : V) : Option Bool :=
  if x ∈ M.inside t 0 then some false else if x ∈ M.inside t 1 then some true else none

theorem on_belt (M : Mesh V F) (t : F → Bit) : {x | M.side t x = none} = M.belt t := by
  ext x; simp [side,belt]; split_ifs <;> simp_all

theorem Closed.colour (h : M.Closed) (t : F → Bit) (x : V) (b : Bool) :
    M.side t x = some b ↔ x ∈ M.inside t (bit b) := by
  obtain ⟨i,hi⟩ := h.cover x
  have ne (a : x ∈ M.inside t 1) : x ∉ M.inside t 0 :=
    fun c => zero_ne_one ((c i hi).symm.trans (a i hi))
  cases b <;> unfold side bit <;> split_ifs <;> simp_all

theorem Closed.agree (h : M.Closed) {x y b c} (a : M.graph.Adj x y)
    (l : M.side t x = some b) (r : M.side t y = some c) : b = c := by
  obtain ⟨i,_,_,v⟩ := h.two a
  obtain ⟨p,q⟩ := (v i).mpr (.inl rfl)
  have e := (((h.colour ..).mp l) i p).symm.trans (((h.colour ..).mp r) i q)
  cases b <;> cases c <;> simp [bit] at *

variable [Fintype F] [Fintype V] [LinearOrder V]

theorem short_cycle (h : M.Closed) (ex : M.Exact) {J : Set (Set V)} (large : Large J) :
    ∃ t, M.Bond t ∧ ∃ c : M.Contour t, (c.walk.length:ℝ) ≤ √(8*Fintype.card V) ∧
      ∀ b, M.inside t b ∉ J := by
  obtain ⟨t,bond,le,ok⟩ := separator h ex large
  obtain ⟨c⟩ := bond.contour ex
  exact ⟨_,bond,c,by rwa [c.length h],ok⟩

end Diao.Mesh

namespace Diao

variable {s : Counts} {V : Type}

structure Pins (s : Counts) (V : Type) where
  crossing : Fin s.crossings ↪ V
  first : Fin s.ends ↪ V
  window : Fin s.windows ↪ V

namespace Pins

variable (P : Pins s V)

def mass (A : Set V) : ℝ :=
  (P.crossing ⁻¹' A).ncard + (P.first ⁻¹' A).ncard * (s.ends:ℝ)^(3/4:ℝ) +
  (P.window ⁻¹' A).ncard * (s.windows:ℝ)^(83:ℝ)

def heavy := {A : Set V | A = univ ∨ 2*s.weight/3 < P.mass A}

private theorem twice {k : ℕ} (f : Fin k ↪ V) {A B C : Set V}
    (miss : ¬ ∃ x, x ∈ A ∧ x ∈ B ∧ x ∈ C) :
    ((f ⁻¹' A).ncard:ℝ) + (f ⁻¹' B).ncard + (f ⁻¹' C).ncard ≤ 2*k := by
  have eq (U : Set V) : ((f ⁻¹' U).ncard:ℝ) = ∑ i, if f i ∈ U then 1 else 0 := by
    have h : f ⁻¹' U = ↑(Finset.univ.filter fun i => f i ∈ U) := by ext; simp
    rw [h,ncard_coe_finset,Finset.natCast_card_filter]
  rw [eq,eq,eq,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  have cost : ∑ _ : Fin k, (2:ℝ) = 2*k := by simp [mul_comm]
  rw [← cost]
  refine Finset.sum_le_sum fun i _ => ?_
  have no (a : f i ∈ A) (b : f i ∈ B) (c : f i ∈ C) := miss ⟨_,a,b,c⟩
  split_ifs <;> first | exact (no (by assumption) (by assumption) (by assumption)).elim | norm_num

theorem full : P.mass univ = s.weight := by
  have hp : (s.ends:ℝ)^(7/4:ℝ) = s.ends * (s.ends:ℝ)^(3/4:ℝ) := by
    rw [show (7/4:ℝ) = 1 + 3/4 by norm_num,rpow_add' (by positivity) (by norm_num),rpow_one]
  have hw : (s.windows:ℝ)^(84:ℝ) = s.windows * (s.windows:ℝ)^(83:ℝ) := by
    rw [show (84:ℝ) = 1 + 83 by norm_num,rpow_add' (by positivity) (by norm_num),rpow_one]
  simp [mass,Counts.weight,hp,hw]

theorem large [Nonempty V] : Mesh.Large P.heavy := by
  refine ⟨.inl rfl,?_⟩
  intro A ha B hb C hc
  have each (U) (h : U ∈ P.heavy) : 2*s.weight/3 ≤ P.mass U := by
    rcases h with rfl|h
    · have : 0 ≤ s.weight := by unfold Counts.weight; positivity
      rw [P.full]; linarith
    exact h.le
  by_contra miss
  have a := twice P.crossing miss
  have b := mul_le_mul_of_nonneg_right (twice P.first miss) (by positivity : 0 ≤ (s.ends:ℝ)^(3/4:ℝ))
  have c := mul_le_mul_of_nonneg_right (twice P.window miss) (by positivity : 0 ≤ (s.windows:ℝ)^(83:ℝ))
  have le : P.mass A + P.mass B + P.mass C ≤ 2*s.weight := by
    rw [← P.full]
    simp only [mass,preimage_univ,ncard_univ,Nat.card_fin]
    linarith only [a,b,c]
  have all (U) (h : U ∈ P.heavy) (small : P.mass U ≤ 2*s.weight/3) : U = univ :=
    h.resolve_right small.not_gt
  apply miss
  rw [all _ ha (by linarith only [le,each _ hb,each _ hc]),
    all _ hb (by linarith only [le,each _ ha,each _ hc]),
    all _ hc (by linarith only [le,each _ ha,each _ hb])]
  exact ⟨Classical.arbitrary V,trivial,trivial,trivial⟩

variable {F : Type} (M : Mesh V F)

def census (t : F → Bit) : Census s V := ⟨M.side t,P.crossing,P.first,P.window⟩

theorem load (h : M.Closed) (t : F → Bit) (b) :
    (P.census M t).load b = P.mass (M.inside t (Mesh.bit b)) := by
  have e {k : ℕ} (f : Fin k ↪ V) : (P.census M t).strict f b = f ⁻¹' M.inside t (Mesh.bit b) := by
    ext i; exact h.colour t (f i) b
  unfold Census.load
  rw [e,e,e]; rfl

theorem separator [Fintype F] [Fintype V] (h : M.Closed) (ex : M.Exact)
    (size : Fintype.card V ≤ 64*s.order) :
    ∃ t, M.Bond t ∧ Nonempty (M.Contour t) ∧
      ((P.census M t).wall.ncard:ℝ) ≤ √(8*(64*s.order:ℝ)) ∧
      ∀ b, (P.census M t).load b ≤ 2*s.weight/3 := by
  let _ : Nonempty V := M.conn.nonempty
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨t,bond,c,le,ok⟩ := Mesh.short_cycle h ex P.large
  refine ⟨t,bond,⟨c⟩,?_,fun b => ?_⟩
  · rw [c.length h,← M.on_belt] at le
    refine le.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    exact_mod_cast size
  rw [P.load M h]
  exact le_of_not_gt fun lt => ok _ (.inr lt)

end Pins

#print axioms Mesh.short_cycle
#print axioms Pins.separator

end Diao
end
