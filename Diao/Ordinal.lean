module

public import Diao.Buckets

/-! Number the teeth of a slot by its actual order on the selected
side. The two numberings agree on an ordinary slot. -/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Signals

variable {J : Type} {q R : ℕ} (P : Signals q J) [Finite J]

def key (b : Bool) (t : Bin J) (a : Wire q J) := if P.flag t then signed b a.2 else P.mid a.1

def rank (b t a) := {w ∈ P.group b t | P.key b t w < P.key b t a}.ncard

variable {P} {b : Bool} {t : Bin J} {a w : Wire q J}

lemma key_inj (P : Signals q J) (b t) : InjOn (P.key b t) (P.group b t) := by
  intro a ma w mw e
  unfold key at e
  split at e
  next h =>
    obtain ⟨j,rfl⟩ := (P.flagged _).mp h
    exact Prod.ext (((P.odd_only _ _).mp ma.1).trans ((P.odd_only _ _).mp mw.1).symm) (signed_inj b e)
  next h =>
    obtain ⟨i,k⟩ := P.straight ma (Bool.eq_false_iff.mpr h)
    have l := P.mid.injective e
    have u := ma.2; have v := mw.2
    obtain ⟨x,d⟩ := P.ordinary i
    rw [k,d] at u; rw [← l,k,d] at v
    exact Prod.ext l ((show a.2 = x from u).trans (Eq.symm v))

lemma rank_lt (m : a ∈ P.group b t) : P.rank b t a < (P.group b t).ncard :=
  ncard_lt_ncard ⟨sep_subset _ _,fun s => lt_irrefl _ (s m).2⟩ (P.finite_group _ _)

lemma rank_inc (m : a ∈ P.group b t) (lt : P.key b t a < P.key b t w) : P.rank b t a < P.rank b t w :=
  ncard_lt_ncard ⟨fun _ k => ⟨k.1,k.2.trans lt⟩,fun s => lt_irrefl _ (s ⟨m,lt⟩).2⟩
    ((P.finite_group _ _).subset (sep_subset _ _))

lemma rank_full (P : Signals q J) (b t) {i} (m : i < (P.group b t).ncard) :
    ∃ a ∈ P.group b t, P.rank b t a = i := by
  have inj : InjOn (P.rank b t) (P.group b t) := by
    intro a s w u h
    rcases lt_trichotomy (P.key b t a) (P.key b t w) with l|l|l
    · exact ((rank_inc s l).ne h).elim
    · exact P.key_inj _ _ s u l
    exact ((rank_inc u l).ne h.symm).elim
  have eq : P.rank b t '' P.group b t = ↑(Finset.range (P.group b t).ncard) := by
    apply eq_of_subset_of_ncard_le _ _ (Finset.finite_toSet _)
    · rintro _ ⟨a,k,rfl⟩; exact Finset.mem_range.mpr (rank_lt k)
    rw [inj.ncard_image,ncard_coe_finset,Finset.card_range]
  exact eq.symm.subset (show i ∈ Finset.range _ from Finset.mem_range.mpr m)

lemma rank_same (n : P.flag t = false) (a b c) : P.rank b t a = P.rank c t a := by
  simp only [rank,key,n,ite_false,Bool.false_eq_true,P.same_group n b c]

def Capacity (P : Signals q J) (R : ℕ) := ∀ b t, (P.group b t).ncard ≤ R*R

def table (h : P.Capacity R) : Ledger R (2*Nat.card J+1) where
  split := P.flag
  left t := (P.group false t).ncard
  right t := (P.group true t).ncard
  matchOrd _ n := congrArg ncard (P.same_group n _ _)
  capL := h false
  capR := h true

lemma sizes (h : P.Capacity R) (b t) : (table h).sizes b t = (P.group b t).ncard := by cases b <;> rfl

theorem large (P : Signals q J) (n : ℕ) : ∃ R : ℕ, 0 < R ∧ n ≤ R*R ∧
    ∃ h : P.Capacity R, ∀ a, (table h).count a ≤ R*R := by
  let s (b : Bool) := ∑ t, (P.group b t).ncard
  let R := n + s false + s true + 1
  have pos : 0 < R := Nat.succ_pos _
  have big := Nat.le_mul_of_pos_right R pos
  have bound (b t) : (P.group b t).ncard ≤ s b := Finset.single_le_sum
    (f := fun t => (P.group b t).ncard) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  have cap : P.Capacity R := fun b t => (bound b t).trans (by cases b <;> omega)
  refine ⟨R,pos,by omega,cap,?_⟩
  rintro (b|j)
  · change ∑ t, (table cap).sizes b t ≤ _
    simp only [sizes]; change s b ≤ _; cases b <;> omega
  change (P.group true j.val).ncard + (P.group false j.val).ncard ≤ _
  have := bound true j.val; have := bound false j.val; omega

#print axioms rank_full
#print axioms large

end Diao.Signals
end
