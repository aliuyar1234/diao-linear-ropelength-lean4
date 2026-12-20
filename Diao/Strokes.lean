module

public import Diao.Slate

/-!
Pulling back the horizontal strokes gives exactly the bars and elbows of
the diagram, with the two sides of a tower independent of one another.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao.Rack

variable {R k : ℕ} {D : ℝ} {p : Space} (B : Rack R k D) (P : Ledger R k)

private lemma test {j : Fin k} {i : ℕ} (hi : i < R*R) (y : p 1 = B.atY j i)
    (m : p ∈ B.skin P 0) (z : 0 ≤ p 2) :
    (P.split j = false → p 2 = 0) ∧
    (P.split j = true → (|p 0| = L R ∨ p 2 = 0 ∧ L R ≤ |p 0|)) := by
  have tooth : |p 1-B.site j| < L R := by rw [y]; exact B.tooth j hi
  rcases m with h|h
  · have e := (B.flat_top P h).antisymm z
    refine ⟨fun _ => e,fun hj => .inr ⟨e,?_⟩⟩
    have w := h.2.2 e j hj
    rw [add_zero,footDist,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,le_max_iff] at w
    exact w.resolve_right tooth.not_ge
  obtain ⟨_,l,hl,r,_⟩ := B.tuck_hit P h
  have ne : l = j := by
    by_contra e
    linarith [B.far e,abs_sub_le (B.site l) (p 1) (B.site j),abs_sub_comm (B.site l) (p 1),
      B.y_le l p,B.size]
  subst l
  rw [footDist,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_eq_iff] at r
  exact ⟨fun h => by rw [hl] at h; contradiction,fun _ => .inl
    (r.resolve_right (fun h => tooth.ne h.1)).1⟩

private lemma reflected (A : Set Space) : p ∈ reflectX '' A ↔ reflectX p ∈ A := by
  have twice (q : Space) : reflectX (reflectX q) = q := by
    ext i; fin_cases i; exacts [neg_neg _,rfl,rfl]
  exact ⟨by rintro ⟨q,h,rfl⟩; rwa [twice],fun h => ⟨_,h,twice _⟩⟩

private lemma visible (m : p ∈ B.skin P 0) : p ∈ B.skeleton P ↔
    0 ≤ p 2 ∧ ∃ j b, (∃ l : Fin (P.sizes b j), p 1 = B.atY j l) ∧
      (P.split j = true → 0 ≤ signed b (p 0)) := by
  obtain ⟨x,hi⟩ := B.limits P m
  constructor
  · intro h
    obtain ⟨j,v⟩ := mem_iUnion.mp h
    rw [flat] at v
    split at v
    · rw [mem_union,reflected] at v
      rcases v with a|a
      · have x : L R ≤ -p 0 := B.flat_side a
        obtain ⟨l,y,_,_,u⟩ := mem_iUnion.mp a
        exact ⟨u.elim And.right (fun e => e.1.ge),j,false,⟨l,y⟩,fun _ => B.size.le.trans x⟩
      have x := B.flat_side a
      obtain ⟨l,y,_,_,u⟩ := mem_iUnion.mp a
      exact ⟨u.elim And.right (fun e => e.1.ge),j,true,⟨l,y⟩,fun _ => B.size.le.trans x⟩
    next off =>
      obtain ⟨l,y,_,_,z⟩ := mem_iUnion.mp v
      exact ⟨z.ge,j,false,⟨l,y⟩,fun e => (off e).elim⟩
  rintro ⟨z,j,b,⟨l,y⟩,dir⟩
  obtain ⟨straight,bent⟩ := B.test P (l.isLt.trans_le (P.cap b j)) y m z
  refine mem_iUnion.mpr ⟨j,?_⟩
  rw [flat]
  cases hj : P.split j
  · have eq : P.sizes b j = P.left j := by cases b; rfl; exact (P.matchOrd j hj).symm
    exact mem_iUnion.mpr ⟨l.cast eq,y,(abs_le.mp x).1,(abs_le.mp x).2,straight hj⟩
  have slope := bent hj
  rw [← abs_signed b (p 0),abs_of_nonneg (dir hj),← add_zero (L R)] at slope
  have arm := slope.imp (fun e => And.intro e z) id
  cases b
  · left
    rw [reflected]
    exact mem_iUnion.mpr ⟨l,y,(neg_le_abs _).trans x,hi,arm⟩
  right; exact mem_iUnion.mpr ⟨l,y,(le_abs_self _).trans x,hi,arm⟩

theorem slate_path (v : B.skin P 0) : (B.slate P v).val ∈ B.strokes P ↔ v.val ∈ B.skeleton P := by
  let p := v.val
  have m : p ∈ B.skin P 0 := v.property
  change B.tuck p ∈ B.strokes P ↔ p ∈ B.skeleton P
  rw [B.visible P m,strokes,mem_ofPred_eq]
  have height : (B.tuck p) 2 = 0 ↔ 0 ≤ p 2 := min_eq_right_iff
  rw [height,and_congr_right_iff]
  intro z
  have d := move_size z (B.limits P m).2
  refine exists_congr fun j => exists_congr fun b => and_congr (exists_congr fun i => ?_) ?_
  · have e := (B.ys.half.strict d).injective.eq_iff (a := p 1) (b := B.atY j i)
    rw [B.fixed_mark j (i.isLt.trans_le (P.cap b j))] at e
    exact e
  exact imp_congr_right fun _ => B.sign b (by linarith [B.size] : |drift (p 2)| ≤ _)

#print axioms slate_path

end Diao.Rack
end
