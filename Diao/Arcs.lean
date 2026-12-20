module

public import Diao.Secants

/-!
Cut an actual simple closed curve at any nonempty finite set of points.
The half-open edges cover exactly once. In particular inserting further
marks cannot leave an unrecorded arc, even on the interval through zero.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao

structure Arcs (K V : Set Space) where
  arc : V → ℝ → Space
  following : Equiv.Perm V
  cont : ∀ i, Continuous (arc i)
  start : ∀ i, arc i 0 = i.val
  stop : ∀ i, arc i 1 = (following i).val
  interior : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, arc i t ∉ V
  cover : (⋃ i, arc i '' Ico 0 1) = K
  unique : ∀ i j, ∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, arc i s = arc j t → i = j ∧ s = t

variable {K V : Set Space} {γ : ℝ → Space} {P : ℝ}

lemma Arcs.contains (a : Arcs K V) (i : V) : MapsTo (a.arc i) (Icc 0 1) K := by
  intro t ht
  apply a.cover.subset
  rcases ht.2.eq_or_lt with rfl|lt
  · exact mem_iUnion.mpr ⟨_,0,⟨le_rfl,zero_lt_one⟩,(a.start (a.following i)).trans (a.stop i).symm⟩
  exact mem_iUnion.mpr ⟨i,t,⟨ht.1,lt⟩,rfl⟩

namespace SimpleTrace

variable (h : SimpleTrace γ P)

include h in
private lemma align {x y : ℝ} (eq : γ x = γ y) (w : ℝ) : γ (x-w) = γ (y-w) := by
  obtain ⟨k,⟨lo,hi⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico h.pos y x
  have ey : x = y - k • P := lo.eq_or_lt.resolve_right fun lt =>
    h.simple _ _ lt hi (eq.trans (h.period.sub_zsmul_eq _).symm)
  rw [ey,sub_right_comm,h.period.sub_zsmul_eq]

include h in
private lemma finite_hits (hv : V.Finite) (s : ℝ) : (Ioc s (s+P) ∩ γ ⁻¹' V).Finite := by
  refine hv.of_injOn (f := γ) (fun _ hx => hx.2) ?_
  intro x hx y hy e
  rcases lt_trichotomy x y with lt|eq|lt
  · exact (h.simple _ _ lt (by linarith only [hy.1.2,hx.1.1]) e).elim
  · exact eq
  exact (h.simple _ _ lt (by linarith only [hx.1.2,hy.1.1]) e.symm).elim

include h in
private lemma first_return (hv : V.Finite) {s : ℝ} (hs : γ s ∈ V) :
    ∃ L > (0:ℝ), γ (s+L) ∈ V ∧ ∀ x ∈ Ioo (0:ℝ) L, γ (s+x) ∉ V := by
  have mem : s+P ∈ Ioc s (s+P) ∩ γ ⁻¹' V :=
    ⟨⟨lt_add_of_pos_right s h.pos,le_rfl⟩,show γ (s+P) ∈ V by rwa [h.period]⟩
  obtain ⟨t,⟨⟨lo,hi⟩,ht⟩,first⟩ := (h.finite_hits hv s).isCompact.exists_isMinOn ⟨_,mem⟩
    continuousOn_id
  refine ⟨t-s,sub_pos.mpr lo,by rwa [add_sub_cancel],?_⟩
  intro x hx he
  have le : t ≤ s+x := first ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,he⟩
  linarith only [hx.2,le]

include h in
private lemma last_visit (hv : V.Finite) (ne : V.Nonempty) (sub : V ⊆ range γ) (t : ℝ) :
    ∃ s ≤ t, γ s ∈ V ∧ ∀ x ∈ Ioc s t, γ x ∉ V := by
  obtain ⟨v,hv'⟩ := ne
  obtain ⟨u,rfl⟩ := sub hv'
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ioc h.pos u (t-P)
  have he : u-k • P ∈ Ioc (t-P) (t-P+P) ∩ γ ⁻¹' V :=
    ⟨hk,show γ (u-k • P) ∈ V by rwa [h.period.sub_zsmul_eq]⟩
  obtain ⟨s,⟨⟨lo,hi⟩,mem⟩,last⟩ := (h.finite_hits hv (t-P)).isCompact.exists_isMaxOn ⟨_,he⟩
    continuousOn_id
  refine ⟨s,by linarith,mem,fun x hx hx' => ?_⟩
  exact hx.1.not_ge (show x ≤ s from last ⟨⟨lo.trans hx.1,by linarith [hx.2]⟩,hx'⟩)

include h in
theorem subdivide (hv : V.Finite) (ne : V.Nonempty) (sub : V ⊆ range γ) :
    Nonempty (Arcs (range γ) V) := by
  let _ : Finite V := hv.to_subtype
  choose a ha using (fun v : V => show ∃ s, γ s = v.val from sub v.property)
  have start (v : V) : γ (a v) ∈ V := (ha v).symm ▸ v.property
  choose L pos stop no using fun v => h.first_return hv (start v)
  let b (v : V) : V := ⟨_,stop v⟩
  -- Travel backwards from a common point. The shorter positive distance
  -- would put a mark strictly inside the other edge.
  have back (i j : V) (s t : ℝ) (eq : γ (a i+s) = γ (a j+t)) (gap : t-s < L j) : t ≤ s := by
    by_contra! lt
    have e := h.align eq s
    rw [add_sub_cancel_right,add_sub_assoc] at e
    exact no j _ ⟨sub_pos.mpr lt,gap⟩ (e ▸ start i)
  have same (i j : V) (s : ℝ) (eq : γ (a i+s) = γ (a j+s)) : i = j := by
    have e := h.align eq s
    rw [add_sub_cancel_right,add_sub_cancel_right,ha,ha] at e
    exact Subtype.ext e
  have inj : Injective b := by
    intro i j e
    have eq : γ (a i + L i) = γ (a j + L j) := congrArg Subtype.val e
    have el := le_antisymm (back j i _ _ eq.symm (by linarith [pos j]))
      (back i j _ _ eq (by linarith [pos i]))
    rw [el] at eq
    exact same i j _ eq
  let f (i : V) (s : ℝ) := γ (a i + s*L i)
  refine ⟨f,Equiv.ofBijective b inj.bijective_of_finite,
    fun i => h.cont.comp (by fun_prop),fun i => by simp [f,ha],fun i => ?_,?_,?_,?_⟩
  · change γ (a i + 1*L i) = γ (a i + L i)
    rw [one_mul]
  · intro i s hs
    exact no _ _ ⟨mul_pos hs.1 (pos i),mul_lt_of_lt_one_left (pos _) hs.2⟩
  · apply subset_antisymm (iUnion_subset fun i => image_subset_iff.mpr (fun x _ => mem_range_self _))
    rintro _ ⟨t,rfl⟩
    obtain ⟨s,le,mem,none⟩ := h.last_visit hv ne sub t
    let i : V := ⟨_,mem⟩
    have lt : t-s < L i := by
      by_contra! bad
      have e := h.align (show γ (a i) = γ s from ha i) (-(L i))
      rw [sub_neg_eq_add,sub_neg_eq_add] at e
      exact none (s+L i) ⟨by linarith [pos i],by linarith⟩ (e ▸ stop i)
    refine mem_iUnion.mpr ⟨i,(t-s)/L i,⟨div_nonneg (sub_nonneg.mpr le) (pos i).le,
      (div_lt_one (pos i)).mpr lt⟩,?_⟩
    have e := h.align (show γ (a i) = γ s from ha i) (s-t)
    simpa [f,div_mul_cancel₀ _ (pos i).ne',sub_sub_eq_add_sub,sub_eq_add_neg,add_comm,add_assoc] using e
  intro i j s hs t ht he
  unfold f at he
  have el := le_antisymm (back j i _ _ he.symm ((sub_le_self _
    (mul_nonneg ht.1 (pos j).le)).trans_lt (mul_lt_of_lt_one_left (pos i) hs.2)))
    (back i j _ _ he ((sub_le_self _ (mul_nonneg hs.1 (pos i).le)).trans_lt
      (mul_lt_of_lt_one_left (pos j) ht.2)))
  rw [el] at he
  obtain rfl := same i j _ he
  exact ⟨rfl,mul_right_cancel₀ (pos _).ne' el⟩

end SimpleTrace

#print axioms SimpleTrace.subdivide

end Diao
end
