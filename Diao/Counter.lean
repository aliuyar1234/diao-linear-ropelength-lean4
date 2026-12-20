module

public import Diao.Tickets

/-! Account for all the inherited ends by the pole of the corresponding
spoke. A fork contributes its rates on this shore; a whole pole sends
its complete tape to one shore. -/

@[expose] public section

open Function Set

noncomputable section
namespace Diao.Material.Caps.Route

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p} {q : ℕ} (R : C.Route q)

def load (b : Bool) (j : Fin p.h) := {i | post p i = j ∧ R.pass i = b}.ncard

lemma total_load (b) : (∑ j, R.load b j) = (R.pass ⁻¹' {b}).ncard := by
  classical
  let I := R.pass ⁻¹' {b}
  let f (i : I) := post p i
  have t := Fintype.sum_fiberwise f (fun _ => (1:ℕ))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,← Nat.card_eq_fintype_card] at t
  refine Eq.trans ?_ (t.trans (Nat.card_coe_set_eq _))
  apply Finset.sum_congr rfl
  intro j _
  let e : {i : I // f i = j} ≃ {i // post p i = j ∧ R.pass i = b} := {
    toFun i := ⟨i.val.val,i.property,i.val.property⟩
    invFun i := ⟨⟨i.val,i.property.2⟩,i.property.1⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact ((Nat.card_congr e).trans (Nat.card_coe_set_eq {i | post p i = j ∧ R.pass i = b})).symm

lemma whole_load (b) (j : R.Whole) : R.load b j = if R.side j = b then p.n j else 0 := by
  have sent (i) (h : post p i = j.val) : R.pass i = R.side j :=
    R.stay i _ (by rw [h]; exact R.ashore j)
  unfold load
  split
  next a =>
    let f (k : Fin (p.n j)) := p.stitch.symm ⟨j,k⟩
    have inj : Injective f := fun _ _ e => eq_of_heq (Sigma.mk.inj (p.stitch.symm.injective e)).2
    have eq : range f = {i | post p i = j.val ∧ R.pass i = b} := by
      refine subset_antisymm (range_subset_iff.mpr fun i => ?_) ?_
      · have h : post p (f i) = j.val := congrArg Sigma.fst (p.stitch.apply_symm_apply ⟨j,i⟩)
        exact ⟨h,(sent _ h).trans a⟩
      rintro i ⟨h,_⟩
      have e := p.stitch.symm_apply_apply i
      change (p.stitch i).1 = _ at h
      generalize p.stitch i = k at h e
      obtain ⟨j',x⟩ := k
      change j' = j.val at h; subst j'
      exact ⟨x,e⟩
    rw [← eq,ncard_range_of_injective inj,Nat.card_fin]
  next a =>
    rw [ncard_eq_zero]
    exact eq_empty_of_forall_notMem fun i m => a ((sent i m.1).symm.trans m.2)

namespace Slice.Stage.Children
variable {R} {r : ℝ} {L : R.Slice r} {S : L.Stage} (Y : S.Children) (k : S.Starts)

theorem kept (b) : (Y.score k).kept b = (R.pass ⁻¹' {b}).ncard := by
  classical
  rw [← R.total_load,← Fintype.sum_subtype_add_sum_subtype (fun j => C.pole j ∈ R.T.J)]
  change (∑ t, if S.P.flag t then S.T.sizes b t else 0) +
    (∑ i, if R.side (R.list i) = b then p.n (R.list i) else 0) = _
  congr 1
  · symm
    let f (j : R.Fork) := S.P.bin (.inr j)
    have inj : Injective f := fun _ _ e => Sum.inr.inj ((S.P.odd_only _ _).mp e)
    apply Fintype.sum_of_injective f inj
    · intro t n; exact ite_eq_right fun m => n ((S.P.flagged t).mp m)
    intro j; unfold f
    rw [ite_eq_left (S.P.fork j),T,Signals.sizes,S.P.fork_size,S.count]; rfl
  exact Fintype.sum_equiv R.list _ _ fun i => (R.whole_load b (R.list i)).symm

lemma sizes (P : Picture Y.f (Y.score k)) (b) : (Y.w b).size = R.counts b := by
  obtain ⟨e,_⟩ := P.stencil
  have hit : (Y.w b).size.ends = (R.counts b).ends := by
    have t := e.population b
    rw [Y.kept,Y.through] at t; exact t
  have v := L.population (Y.child b)
  have h : (Y.w b).size.windows = (R.counts b).windows := Y.windows b
  change Counts.mk (Y.w b).size.crossings (Y.w b).size.ends (Y.w b).size.windows = _
  rw [v,hit,h]

#print axioms sizes

end Slice.Stage.Children
end Diao.Material.Caps.Route
end
