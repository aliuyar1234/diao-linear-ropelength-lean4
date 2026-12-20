module

public import Diao.Slice
public import Diao.Picture

/-! Sort the split windows, not the whole lists of through strands.
There is one ordinary slot in each intervening gap, including the
initial and final gap. Empty slots carry no charge. -/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Signals

variable {J : Type} {q : ℕ} (P : Signals q J)

abbrev Bin (J : Type) := Fin (2*Nat.card J+1)
abbrev Wire (q : ℕ) (J : Type) := (Fin q ⊕ J) × ℝ

def before (i) := {j : J | P.mid (.inr j) < P.mid i}

variable [Finite J]

def bin (i : Fin q ⊕ J) : Bin J := ⟨2*(P.before i).ncard + Sum.elim (fun _ => 0) (fun _ => 1) i,by
  have h := ncard_le_card (P.before i)
  cases i with
  | inl => simp only [Sum.elim_inl]; omega
  | inr j =>
    have u := ncard_lt_ncard (show P.before (.inr j) ⊂ univ from
      ⟨subset_univ _,fun s => lt_irrefl (P.mid (.inr j)) (s (mem_univ j))⟩)
    rw [ncard_univ] at u; simp only [Sum.elim_inr]; omega⟩

lemma more {j k} (l : P.mid (.inr j) < P.mid k) : (P.before (.inr j)).ncard < (P.before k).ncard :=
  ncard_lt_ncard ⟨fun _ w => lt_trans w l,fun s => lt_irrefl (P.mid (.inr j)) (s (show j ∈ P.before k from l))⟩

lemma rising {i k} (l : P.mid i < P.mid k) : P.bin i ≤ P.bin k := by
  have sub : P.before i ⊆ P.before k := fun _ m => lt_trans m l
  have a := ncard_le_ncard sub
  change (P.bin i).val ≤ (P.bin k).val
  cases i with
  | inl => cases k <;> simp only [bin,Sum.elim_inl,Sum.elim_inr] <;> omega
  | inr j =>
    have m := P.more l
    cases k <;> simp only [bin,Sum.elim_inl,Sum.elim_inr] <;> omega

lemma prior {i k} (l : P.bin i < P.bin k) : P.mid i < P.mid k := by
  rcases lt_trichotomy (P.mid i) (P.mid k) with h|h|h
  · exact h
  · exact (l.ne (congrArg _ (P.mid.injective h))).elim
  exact (l.not_ge (P.rising h)).elim

lemma odd_only (i) (j : J) : P.bin i = P.bin (.inr j) ↔ i = .inr j := by
  have asc {j k : J} (l : P.mid (.inr j) < P.mid (.inr k)) : P.bin (.inr j) < P.bin (.inr k) := by
    have m := P.more l
    simp only [Fin.lt_def,bin,Sum.elim_inr]; omega
  refine ⟨fun e => ?_,congrArg _⟩
  cases i with
  | inl k => have a := congrArg Fin.val e; simp only [bin,Sum.elim_inl,Sum.elim_inr] at a; omega
  | inr k =>
    rcases lt_trichotomy (P.mid (.inr k)) (P.mid (.inr j)) with l|l|l
    · exact ((asc l).ne e).elim
    · exact P.mid.injective l
    exact ((asc l).ne e.symm).elim

def flag (t : Bin J) : Bool := by
  classical
  exact decide (∃ j, P.bin (.inr j) = t)

lemma flagged (t) : P.flag t = true ↔ ∃ j, P.bin (.inr j) = t := by classical exact decide_eq_true_iff
lemma fork (j) : P.flag (P.bin (.inr j)) = true := (P.flagged _).mpr ⟨j,rfl⟩
lemma plain (i) : P.flag (P.bin (.inl i)) = false := Bool.eq_false_iff.mpr fun e => by
  obtain ⟨j,v⟩ := (P.flagged _).mp e
  exact Sum.inl_ne_inr ((P.odd_only _ j).mp v.symm)

def positions : J ≃ {t // P.flag t = true} :=
  Equiv.ofBijective (fun j => ⟨_,P.fork j⟩) ⟨fun _ j e => Sum.inr.inj
    ((P.odd_only _ j).mp (congrArg Subtype.val e)),by
    rintro ⟨t,h⟩; obtain ⟨j,rfl⟩ := (P.flagged t).mp h; exact ⟨j,rfl⟩⟩

def group (b : Bool) (t : Bin J) := {a : Wire q J | P.bin a.1 = t ∧ a.2 ∈ P.rate a.1 b}

lemma finite_group (b t) : (P.group b t).Finite := by
  have h := finite_iUnion fun i => (P.fin i b).image (Prod.mk i)
  exact h.subset (fun a m => mem_iUnion.mpr ⟨a.1,a.2,m.2,rfl⟩)

lemma fork_size (j b) : (P.group b (P.bin (.inr j))).ncard = (P.rate (.inr j) b).ncard := by
  have h : P.group b (P.bin (.inr j)) = Prod.mk (.inr j) '' P.rate (.inr j) b := by
    refine subset_antisymm ?_ ?_
    · rintro ⟨i,v⟩ ⟨e,m⟩
      obtain rfl : i = .inr j := (P.odd_only _ j).mp e
      exact ⟨v,m,rfl⟩
    rintro _ ⟨v,h,rfl⟩; exact ⟨rfl,h⟩
  rw [h,ncard_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)]

lemma straight {a : Wire q J} {t b} (m : a ∈ P.group b t) (no : P.flag t = false) :
    ∃ i, a.1 = .inl i := by
  rcases h : a.1 with i|j
  · exact ⟨i,rfl⟩
  rw [← m.1,h,P.fork] at no; contradiction

lemma same_group {t} (n : P.flag t = false) (b c) : P.group b t = P.group c t := by
  suffices ∀ b c, P.group b t ⊆ P.group c t from subset_antisymm (this b c) (this c b)
  intro b c a m
  obtain ⟨i,e⟩ := P.straight m n
  obtain ⟨v,h⟩ := P.ordinary i
  exact ⟨m.1,by rw [e,h,← h b,← e]; exact m.2⟩

lemma common (b) : (∑ t, if P.flag t then 0 else (P.group b t).ncard) = q := by
  let f (i : Fin q) := P.bin (.inl i)
  have s := Fintype.sum_fiberwise f (fun _ => (1:ℕ))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Fintype.card_fin] at s
  refine Eq.trans ?_ s
  apply Finset.sum_congr rfl
  intro t _
  rw [← Nat.card_eq_fintype_card]
  refine Eq.trans ?_ (Nat.card_coe_set_eq (s := {i | f i = t})).symm
  cases h : P.flag t
  · change (P.group b t).ncard = _
    let g (i) : Wire q J := (.inl i,(P.ordinary i).choose)
    have eq : P.group b t = g '' {i | f i = t} := by
      refine subset_antisymm ?_ ?_
      · intro a m
        obtain ⟨i,e⟩ := P.straight m h
        have v := m.2; rw [e,(P.ordinary i).choose_spec] at v
        exact ⟨i,show P.bin (.inl i) = t from e ▸ m.1,Prod.ext e.symm (Eq.symm v)⟩
      rintro _ ⟨i,k,rfl⟩; exact ⟨k,((P.ordinary i).choose_spec b).symm.subset (mem_singleton _)⟩
    rw [eq,ncard_image_of_injective _ (fun _ _ e => Sum.inl.inj (congrArg Prod.fst e))]
  have eq : {i | f i = t} = ∅ := eq_empty_of_forall_notMem fun i (e : f i = t) => by
    rw [← e,show P.flag (f i) = false from P.plain i] at h; contradiction
  simp [eq]

#print axioms positions
#print axioms common

end Diao.Signals
end
