module

public import Diao.Horizon
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
One residue class of levels costs at most N/r. A fundamental cycle then
costs at most N/r + 2(r-1) vertices. The ceiling of √(N/2) works also
for small N. There is no assumption on the diameter of the triangulation.
-/

@[expose] public section

open Set Function Real
open scoped Classical

noncomputable section
namespace Diao.Mesh

variable {V F : Type} {r k : ℕ}

def pick (r k d : ℕ) := d % r = k

private lemma low_cost (h : k < r) (d : ℕ) (l : d ≤ k) : cost (pick r k) 0 d ≤ r-1 := by
  rcases l.eq_or_lt with rfl|lt
  · have sel : pick r d d := Nat.mod_eq_of_lt h
    rw [cost,ite_eq_left sel]; split <;> simp_all [pick] <;> omega
  unfold cost; split_ifs <;> omega

private lemma high_cost {d j : ℕ} (p : 0 < r) (sel : pick r k j) (l : d ≤ j+r) :
    cost (pick r k) j d ≤ r-1 := by
  rw [cost,ite_eq_left sel]
  rcases l.eq_or_lt with rfl|lt
  · have next : pick r k (j+r) := (Nat.add_mod_right ..).trans sel
    rw [ite_eq_left next]; omega
  split <;> omega

lemma floor_level (h : k < r) {a b : ℕ} (l : a ≤ b+1) (u : b ≤ a+1) :
    ∃ j, (pick r k j ∨ j = 0) ∧ j ≤ a ∧ j ≤ b ∧
      cost (pick r k) j a ≤ r-1 ∧ cost (pick r k) j b ≤ r-1 := by
  have p : 0 < r := by omega
  by_cases first : min a b < k
  · exact ⟨0,.inr rfl,Nat.zero_le _,Nat.zero_le _,low_cost h a (by omega),low_cost h b (by omega)⟩
  let n := min a b-k
  let j := k+r*(n/r)
  have sel : pick r k j := (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt h)
  have div := Nat.mod_add_div n r
  have small := Nat.mod_lt n p
  have lower : j ≤ min a b := by unfold j; omega
  have upper : max a b ≤ j+r := by unfold j; omega
  exact ⟨j,.inl sel,(le_min_iff.mp lower).1,(le_min_iff.mp lower).2,
    high_cost p sel (max_le_iff.mp upper).1,high_cost p sel (max_le_iff.mp upper).2⟩

variable [Fintype V] (M : Mesh V F)

theorem sparse (o : V) (p : 0 < r) :
    ∃ k < r, (M.charged o (pick r k)).ncard ≤ Fintype.card V / r := by
  let f (x : V) : Fin r := ⟨M.graph.dist o x % r,Nat.mod_lt _ p⟩
  have bound : Fintype.card V < Fintype.card (Fin r) * (Fintype.card V / r+1) := by
    rw [Fintype.card_fin,mul_comm]
    exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  obtain ⟨k,hk⟩ := Fintype.exists_card_fiber_lt_of_card_lt_mul f bound
  have eq : M.charged o (pick r k.val) = ↑(Finset.univ.filter fun x => f x = k) := by
    ext x; simp [charged,pick,Fin.ext_iff,f]
  exact ⟨_,k.isLt,by rw [eq,ncard_coe_finset]; exact Nat.le_of_lt_succ hk⟩

lemma optimal (N : ℕ) (p : 0 < N) : ∃ r : ℕ, 0 < r ∧
    ((N/r + (r-1+(r-1)):ℕ):ℝ) ≤ √(8*(N:ℝ)) := by
  let s := √((N:ℝ)/2)
  have pos : 0 < s := by unfold s; positivity
  have sq : s^2 = (N:ℝ)/2 := Real.sq_sqrt (by positivity)
  let r := ⌈s⌉₊
  have pr : 0 < r := Nat.ceil_pos.mpr pos
  have lo : s ≤ r := Nat.le_ceil _
  have hi : (r:ℝ) < s+1 := Nat.ceil_lt_add_one pos.le
  have paid : ((N/r:ℕ):ℝ) ≤ 2*s := by
    have a : (r:ℝ) * ((N/r:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N r
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
    nlinarith only [a,sq,mul_le_mul_of_nonneg_right lo pos.le]
  refine ⟨r,pr,?_⟩
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub pr,Nat.cast_one]
  apply le_trans (b := 4*s) (by linarith)
  apply Real.le_sqrt_of_sq_le
  linarith

variable {M} [LinearOrder V] [Fintype F]

/-- A vertex-weighted separator in the dual bond formulation. `J` may be
any family containing the full vertex set with three-wise intersection,
in particular the sets carrying strictly more than 2/3 of the weight. -/
theorem separator (h : M.Closed) (ex : M.Exact) {J : Set (Set V)} (large : Large J) :
    ∃ t, M.Bond t ∧ ((M.belt t).ncard:ℝ) ≤ √(8*Fintype.card V) ∧ ∀ b, M.inside t b ∉ J := by
  let _ := M.conn.nonempty
  obtain ⟨r,pr,le⟩ := optimal (Fintype.card V) Fintype.card_pos
  let o := M.conn.nonempty.some
  obtain ⟨k,lt,small⟩ := M.sparse o pr
  obtain ⟨T⟩ := M.forest o (pick r k)
  obtain ⟨x,y,adj,t,e,bond,sides⟩ := (T.paths ex).balance h large
  have near := adj.diff_dist_adj (u := o)
  obtain ⟨j,sel,dx,dy,cx,cy⟩ := floor_level lt (a := M.graph.dist o x) (b := M.graph.dist o y)
    (by omega) (by omega)
  have count := (T.cycle_bound ex h adj e sel dx dy).trans
    (Nat.add_le_add small (Nat.add_le_add cx cy))
  exact ⟨t,bond,(Nat.cast_le.mpr count).trans le,sides⟩

#print axioms separator

end Diao.Mesh
end
