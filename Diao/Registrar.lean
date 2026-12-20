module

public import Diao.Drive
import TauCeti.Topology.Instances.AddCircle.Lift

/-! A decreasing lift acts on the marked labels by a single reflected
clock. No lower bound on the number of marks is needed. -/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao
open Surgery (Sphere)
open Belt (period)

variable {m n : ℕ} {v : Label n → Sphere} {T : Tape} {i : ℕ} {d : Label n ≃ₜ Label n}

def Letter (v : Label n → Sphere) (T : Tape) (i : ℕ) (d : Label n ≃ₜ Label n) :=
  (∀ j, T i (v (label j)) ⟨n,d (label j)⟩) ∧
  ∃ f : ℝ → ℝ, StrictMono f ∧ (∀ t, f (t+period n) = f t + period n) ∧
    ∀ t : ℝ, T i (v t) ⟨n,d (f t)⟩

lemma Letter.exact (h : ∀ z, T i (v z) ⟨n,d z⟩) : Letter v T i d :=
  ⟨fun _ => h _,id,strictMono_id,fun _ => rfl,fun _ => h _⟩

namespace Letter

variable {D : Diagram} {U : Set Sphere}

lemma same (w : Fringe D m U T i) (e : IsEmbedding v) (r : range v = U)
    (marks : ∀ x, v x ∈ D.upper '' D.knot ↔ x ∈ range label) : n = m := by
  have count {k} {u : Label k → Sphere} (a : Injective u) (b : range u = U)
      (t : ∀ x, u x ∈ D.upper '' D.knot ↔ x ∈ range label) : (U ∩ D.upper '' D.knot).ncard = k := by
    have eq : U ∩ D.upper '' D.knot = range (u ∘ label) := by
      rw [← b]
      ext y
      constructor
      · rintro ⟨⟨x,rfl⟩,h⟩
        obtain ⟨j,rfl⟩ := (t x).mp h; exact ⟨j,rfl⟩
      rintro ⟨j,rfl⟩; exact ⟨mem_range_self _,(t _).mpr (mem_range_self _)⟩
    rw [eq,ncard_range_of_injective (a.comp label_inj),Nat.card_fin]
  exact (count e.injective r marks).symm.trans (count w.emb.injective w.full w.marks)

private lemma reflected {F : ℝ → ℝ} (fall : StrictAnti F) (lap : ∀ x, F (x+period n) = F x-period n)
    (tick : ∀ i : Fin n, (F i.val : Label n) ∈ range label) :
    ∃ k : Fin (n+1), ∀ i : Fin n, (F i.val : Label n) = clock false k (label i) := by
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · exact ⟨0,fun i => Fin.elim0 i⟩
  have per : period n = n := by rw [period,Belt.gaps,max_eq_right pos]
  have endAt : F n = F 0-n := by simpa only [zero_add,per] using lap 0
  have integer (i : Fin n) : ∃ z : ℤ, F i.val = z := by
    obtain ⟨j,h⟩ := tick i
    have eq : ((F i.val-(j.val:ℝ) : ℝ) : Label n) = 0 := by rw [AddCircle.coe_sub,← h,label,sub_self]
    obtain ⟨z,d⟩ := (AddCircle.coe_eq_zero_iff (period n)).mp eq
    rw [zsmul_eq_mul,per] at d
    exact ⟨z*n+j.val,by push_cast; linarith⟩
  have all (i : ℕ) (k : i ≤ n) : ∃ z : ℤ, F i = z := by
    rcases k.eq_or_lt with rfl|l
    · obtain ⟨z,e⟩ := integer ⟨0,pos⟩
      simp only [Nat.cast_zero] at e
      exact ⟨z-i,by rw [endAt,e]; push_cast; rfl⟩
    exact integer ⟨i,l⟩
  have diff (a b : ℕ) (h : a ≤ b) (u : b ≤ n) : F b+b ≤ F a+a := by
    induction b, h using Nat.le_induction with
    | base => exact le_rfl
    | succ b h ih =>
      obtain ⟨s,hs⟩ := all b (by omega)
      obtain ⟨t,ht⟩ := all (b+1) u
      have d := fall (show (b:ℝ) < ↑(b+1) by exact_mod_cast Nat.lt_succ_self b)
      rw [hs,ht] at d
      have k : (t:ℝ)+1 ≤ s := by exact_mod_cast Int.add_one_le_of_lt (show t < s by exact_mod_cast d)
      refine le_trans ?_ (ih (by omega))
      rw [ht,hs,Nat.cast_add,Nat.cast_one]; linarith
  obtain ⟨j,h⟩ := tick ⟨0,pos⟩
  simp only [Nat.cast_zero] at h
  refine ⟨j.rev.castSucc,fun i => ?_⟩
  have hi := diff 0 i (Nat.zero_le _) i.isLt.le
  have lo := diff i n i.isLt.le le_rfl
  simp only [Nat.cast_zero] at hi
  have value : F i.val = F 0-i.val := by linarith
  have phase_eq : phase false j.rev.castSucc = (j.val:ℝ) := by
    change (n:ℝ)-1-j.rev.val = j.val
    rw [Fin.val_rev,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]; ring
  rw [value,AddCircle.coe_sub,← h,label,label,clock.value,phase_eq]
  simp [signed,sub_eq_add_neg,add_comm]

theorem reversed (w : Fringe D m U T i) (e : IsEmbedding v) (r : range v = U)
    (marks : ∀ x, v x ∈ D.upper '' D.knot ↔ x ∈ range label)
    (wrong : ∀ F : ℝ → ℝ, StrictMono F → (∀ x : ℝ, v x = w.edge (F x)) → False) :
    ∃ k, Letter v T i (clock false k) := by
  obtain rfl := same w e r marks
  let _ : Fact (0 < period n) := ⟨Belt.pos n⟩
  obtain ⟨u,act⟩ := parametrize e w.emb.isEmbedding (r.trans w.full.symm)
  obtain ⟨F,c,z⟩ := AddCircle.exists_continuous_lift u.continuous
  have hit (t : ℝ) : v t = w.edge (F t) := by rw [← z,act]
  rcases AddCircle.strictMono_or_strictAnti_of_lift (φ := u) c z with ⟨inc,_⟩|⟨fall,lap⟩
  · exact (wrong F inc hit).elim
  have ticks (j : Fin n) : (F j.val : Label n) ∈ range label := (w.marks _).mp
    ((hit _).symm ▸ (marks (label j)).mpr (mem_range_self _))
  obtain ⟨k,h⟩ := reflected fall lap ticks
  refine ⟨k,fun j => (w.names _ _).mpr ⟨_,(hit j.val).trans (congrArg _ (h j)),rfl⟩,
    fun t => phase false k - F t,fun _ _ d => sub_lt_sub_left (fall d) _,fun t => ?_,fun t => ?_⟩
  · dsimp; rw [lap]; ring
  apply (w.names _ _).mpr
  refine ⟨_,hit t,?_⟩
  rw [clock.value,show signed false (phase false k-F t)+phase false k = F t by simp [signed]]

#print axioms reversed

end Letter
end Diao
end
