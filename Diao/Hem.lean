module

public import Diao.Indent

/-!
Both bent lists and the straight tracks meet the moving boundary in
product segments. In particular a collar never identifies the two
independent lists of a split window.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao.Rack

variable {R k : ℕ} {D u : ℝ} (B : Rack R k D) (P : Ledger R k)

lemma limits {p} (m : p ∈ B.skin P 0) : |p 0| ≤ D ∧ p 2 ≤ 100*L R := by
  simpa only [inset,max_le_iff,sub_nonpos] using B.skin_inset P m

private lemma reflected {p : Space} {A : Set Space} : p ∈ reflectX '' A ↔ reflectX p ∈ A := by
  have e (q : Space) : reflectX (reflectX q) = q := by
    ext i; fin_cases i; exacts [neg_neg _,rfl,rfl]
  exact ⟨by rintro ⟨q,h,rfl⟩; rwa [e],fun h => ⟨_,h,e _⟩⟩

lemma indent_ink (hu : |u| ≤ L R/32) (lo : u ≤ 0) (p : B.skin P 0) :
    B.indent p u ∈ B.skeleton P ↔ p.val ∈ B.skeleton P := by
  let q := B.indent p u
  obtain ⟨x,z⟩ := B.limits P p.property
  obtain ⟨x',z'⟩ := B.limits P ((B.indent_skin P hu lo _).mpr p.property).1
  have y : q 1 = p.val 1 := rfl
  have up : 0 ≤ q 2 ↔ 0 ≤ p.val 2 := by
    exact ((B.indentZ le_rfl u) ▸ (B.capsZ.strict hu).le_iff_le (a := 0) (b := p.val 2) :
      0 ≤ B.capsZ.slide u (p.val 2) ↔ _)
  have ht : q 2 = 0 ↔ p.val 2 = 0 := by
    have e := (B.capsZ.strict hu).injective.eq_iff (a := p.val 2) (b := 0)
    rw [B.indentZ le_rfl] at e; exact e
  have turns (t : ℝ) (st : |t| ≤ L R) :
      (q 0 = t ↔ p.val 0 = t) ∧ (q 0 ≤ t ↔ p.val 0 ≤ t) ∧ (t ≤ q 0 ↔ t ≤ p.val 0) := by
    have a := B.endsX.strict hu
    have v := And.intro (a.injective.eq_iff (a := p.val 0) (b := t))
      (And.intro (a.le_iff_le (a := p.val 0) (b := t)) (a.le_iff_le (a := t) (b := p.val 0)))
    rw [B.indentX st] at v; exact v
  obtain ⟨leq,lge,_⟩ := turns (-L R) (by simp [abs_of_pos B.size])
  obtain ⟨req,_,rge⟩ := turns (L R) (abs_of_pos B.size).le
  have left (v) : reflectX q ∈ elbow (L R) D (100*L R) v 0 ↔
      reflectX p.val ∈ elbow (L R) D (100*L R) v 0 := by
    change (q 1 = v ∧ -q 0 ≤ D ∧ q 2 ≤ _ ∧ (-q 0 = _ ∧ 0 ≤ q 2 ∨ q 2 = 0 ∧ _ ≤ -q 0)) ↔
      (p.val 1 = v ∧ -p.val 0 ≤ D ∧ p.val 2 ≤ _ ∧ (-p.val 0 = _ ∧ 0 ≤ p.val 2 ∨ p.val 2 = 0 ∧ _ ≤ -p.val 0))
    have b : -q 0 ≤ D := (neg_le_abs _).trans x'
    have c : -p.val 0 ≤ D := (neg_le_abs _).trans x
    simp only [b,c,z,show q 2 ≤ 100*L R from z',true_and,add_zero,neg_eq_iff_eq_neg,
      le_neg,up,ht,lge,leq,y]
  have right (v) : q ∈ elbow (L R) D (100*L R) v 0 ↔ p.val ∈ elbow (L R) D (100*L R) v 0 := by
    simp only [elbow,mem_ofPred_eq,y,show q 0 ≤ D from (le_abs_self _).trans x',
      (le_abs_self _).trans x,z,show q 2 ≤ 100*L R from z',true_and,add_zero,up,ht,req,rge]
  have flat (v) : q ∈ bar D v 0 ↔ p.val ∈ bar D v 0 := by
    simp only [bar,mem_ofPred_eq,y,show -D ≤ q 0 from (abs_le.mp x').1,show q 0 ≤ D from (abs_le.mp x').2,
      (abs_le.mp x).1,(abs_le.mp x).2,true_and,ht]
  change q ∈ _ ↔ _
  simp only [skeleton,Rack.flat,bends,bars,mem_iUnion]
  refine exists_congr fun i => ?_
  split
  · simp only [mem_union,reflected,mem_iUnion,left,right]
  simp only [mem_iUnion,flat]

lemma seats (p : B.skin P 0) : (∃ i, p ∈ B.feet P i) ↔
    D ≤ |p.val 0| ∨ 100*L R ≤ p.val 2 := by
  obtain ⟨x,z⟩ := B.limits P p.property
  constructor
  · rintro ⟨b|j,h⟩
    · change p.val 0 = signed b D at h
      exact .inl (by rw [h,abs_signed]; exact le_abs_self _)
    exact .inr (ge_of_eq h.1)
  rintro (a|a)
  · rcases (abs_eq (by linarith [B.size,B.room] : 0 ≤ D)).mp (le_antisymm x a) with h|h
    · exact ⟨.inl true,h⟩
    exact ⟨.inl false,h⟩
  rcases p.property with ⟨_,e,_⟩|⟨_,_,j,h,e⟩
  · linarith [z_le D p.val,B.size]
  exact ⟨.inr ⟨j,h⟩,le_antisymm z a,by
    change |p.val 1-B.site j| ≤ 2*L R; linarith [B.y_le j p.val,B.size]⟩

theorem indent_rim (hu : |u| ≤ L R/32) (lo : u ≤ 0) (p : B.skin P 0) :
    inset D R (B.indent p u) = u ↔ ∃ i, p ∈ B.feet P i := by
  have e := (B.capsZ.strict hu).le_iff_le (a := 100*L R) (b := p.val 2)
  rw [B.capsZ.add (mem_singleton _)] at e
  have le := ((B.indent_skin P hu lo _).mpr p.property).2
  rw [B.seats P,le_antisymm_iff,and_iff_right le,inset,le_max_iff]
  rw [← (B.indent_ends hu p).2,← e]
  exact or_congr le_sub_iff_add_le' le_sub_iff_add_le'

theorem recess : Nonempty (Recess {p | ∃ i, p ∈ B.feet P i}
    {p : B.skin P 0 | p.val ∈ B.skeleton P}) := by
  have hu (t : unitInterval) : |(t:ℝ)-1| ≤ L R/32 := by
    rw [abs_le]; constructor <;> linarith [B.scale.1,t.property.1,t.property.2]
  have lo (t : unitInterval) := sub_nonpos.mpr t.property.2
  have m (p : B.skin P 0) (t : unitInterval) := (B.indent_skin P (hu t) (lo t) _).mpr p.property
  refine ⟨Recess.layers (fun p t => ⟨_,(m p t).1⟩) (fun p => inset D R p+1) ?_ ?_ ?_
    (fun p t => B.indent_ink P (hu t) (lo t) p) ?_ ?_ ?_⟩
  · exact (B.indent_cont.comp (continuous_fst.subtypeVal.prodMk
      (continuous_snd.subtypeVal.sub continuous_const))).subtype_mk _
  · exact fun t _ _ eq => Subtype.ext ((B.indent_bij (hu t)).1 (congrArg Subtype.val eq))
  · intro p; apply Subtype.ext
    change B.indent p (1-1) = p.val
    rw [sub_self]; ext i; fin_cases i; exacts [B.endsX.zero _,rfl,B.capsZ.zero _]
  · intro p t; exact le_sub_iff_add_le.mp (m p t).2
  · intro p t; exact eq_sub_iff_add_eq.symm.trans (B.indent_rim P (hu t) (lo t) p)
  intro t z le
  obtain ⟨x,e⟩ := (B.indent_bij (hu t)).2 z.val
  have h : B.indent x (t-1) ∈ B.reduced P (t-1) := by
    change B.indent x (t-1) = z.val at e
    rw [e]; exact ⟨z.property,le_sub_iff_add_le.mpr le⟩
  exact ⟨⟨x,(B.indent_skin P (hu t) (lo t) x).mp h⟩,Subtype.ext e⟩

#print axioms recess

end Diao.Rack
end
