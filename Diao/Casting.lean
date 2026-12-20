module

public import Diao.Axial

/-!
The cut data needed for a non-leaf. They give charts of the connector
parts in the source and three boundary identifications. There are no
quantifiers over realizations of the children. The only spatial input
is a `Concourse`, which can be obtained from `Fan.dispatch`.
-/

@[expose] public section

open Set

noncomputable section
namespace Diao

/-- `b` is the requested box, `c` has the longest side first. The input
graphs `I,J` are given after translation to the child positions in `c`;
the output graph `P` is in `b`. The clauses following `Aligned` are set
and boundary identities, including the unmarked portions of the rims. -/
def Casting (C U L R : Set Space) (P I J : Boundary) (b c : Box) (D G o : ℝ) :=
  ∃ (a : Roll) (g : Gate) (w : ℝ) (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (s : Gate → Set X) (K : Set X) (r : ∀ t, Avenue D w t) (v : Concourse s K r)
    (f : Concourse.CoreSource C s K) (q : Source C (inkOn (r none))),
    (∀ t, (r t).span = bankLength D w G t) ∧ (r none).narrow ∧ v.Aligned f q ∧
    L ∪ R ∪ (f.src ∪ q.src) = U ∧
    L ∩ (f.src ∪ q.src) ⊆ (v.entry f (some false) G o).section ∧
    R ∩ (f.src ∪ q.src) ⊆ (v.entry f (some true) G o).section ∧
    I.move a.move.symm = v.entry f (some false) G o ∧
    J.move a.move.symm = v.entry f (some true) G o ∧
    ((outlet (a.box c) g q).move a.move).move (b.restore c) = P

variable {D G o δ A M m u v : ℝ} {C U L R : Set Space} {P I J : Boundary} {b c : Box}

theorem Casting.construct (spec : Casting C U L R P I J b c D G o) (room : Bay c D G o)
    (small : δ ≤ 1/8) {Y Z : Tile} (hl : Y.src = L) (hr : Z.src = R)
    (row : Y.target ∪ Z.target ⊆ insideRow c D G o)
    (left : ∀ y ∈ Y.target, y 0 ≤ o-G) (right : ∀ y ∈ Z.target, o+G ≤ y 0)
    (lf : Y.Shows C δ I) (rf : Z.Shows C δ J) :
    ∃ T : Tile, T.target ⊆ c.region ∧ Y.src ∪ Z.src ∪ T.src = U ∧
      ∃ a : Mounted Y Z T C o G δ, ∀ h : Y.Fits Z,
        ((Tile.weld (h.attach a.left a.right)).move (b.restore c)).Shows C δ P := by
  obtain ⟨a,g,w,X,top,compact,s,K,r,W,f,q,len,n,aligned,src,lo,ro,e₁,e₂,e⟩ := spec
  subst L; subst R
  have grid : (Y.move a.move.symm).target ∪ (Z.move a.move.symm).target ⊆
      insideRow (a.box c) D G o := by
    rw [Tile.move_target,Tile.move_target,← image_union]
    exact (image_mono row).trans a.row.image_subset
  have l (y) (hy : y ∈ (Y.move a.move.symm).target) : y 0 ≤ o-G := by
    rw [Tile.move_target] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [a.back]; exact left x hx
  have k (y) (hy : y ∈ (Z.move a.move.symm).target) : o+G ≤ y 0 := by
    rw [Tile.move_target] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [a.back]; exact right x hx
  obtain ⟨T,st,ht,h,finish⟩ := W.span len f q aligned (a.bay room) n g small grid l k lo ro
    (e₁ ▸ lf.move a.move.symm) (e₂ ▸ rf.move a.move.symm)
  refine ⟨_,?_,?_,h.roll a,?_⟩
  · rw [Tile.move_target]; exact (image_mono ht).trans (a.into c).image_subset
  · change Y.src ∪ Z.src ∪ T.src = U; rw [st,src]
  intro fits
  rw [← e]
  exact ((finish (fits.move a.move.symm)).restore a h fits).move _

namespace Atlas

variable {d : Diagram} (S : Atlas d)

abbrev Boundaries := ∀ {p m b}, S.Request p m b → Boundary

def Casts (A M δ : ℝ) : Prop := ∃ view : S.Boundaries,
  (∀ {p m b} (q : S.Request p m b) X, S.accepts q X ↔ X.Shows S.strands δ (view q)) ∧
  ∀ {p l k m b c u v}, Node (S.size p) A m b → M ≤ m → S.cut p l k → b.First c →
    Scale m u → Scale m v → 0 < trim m → trim m ≤ 1/8 → Placed c m u v (gap (S.size p) m) →
    Node (S.size l) A u (c.child m u v) → Node (S.size k) A v (c.child m v u) →
    ∀ q : S.Request p m b, ∃ (i : S.Request l u (c.child m u v)) (j : S.Request k v (c.child m v u)),
      Casting S.strands (S.src p) (S.src l) (S.src k) (view q)
        ((view i).move (leftShift c m u v)) ((view j).move (rightShift c m u v))
        b c (gap (S.size p) m) (trim m*c.x) (offset c m u v)

theorem joins_of_casts (casts : S.Casts A M δ) (small : δ ≤ 1/8) : S.Joins A M δ := by
  obtain ⟨view,accept,cast⟩ := casts
  intro p l k m b c u v h go cut first su sv ht ht' put hl hk q
  obtain ⟨i,j,spec⟩ := cast h go cut first su sv ht ht' put hl hk q
  refine ⟨i,j,?_⟩
  intro L R left right
  let X := L.move (leftShift c m u v)
  let Y := R.move (rightShift c m u v)
  have pos : 0 < m := zero_lt_one.trans_le h.1
  have big : 1 ≤ gap (S.size p) m := by
    have hr : (1:ℝ) ≤ rows m := by exact_mod_cast (show 0 < rows m from Nat.ceil_pos.mpr (by positivity))
    unfold gap
    nlinarith [Nat.cast_nonneg (α := ℝ) (S.size p).windows]
  have row : X.target ∪ Y.target ⊆ insideRow c (gap (S.size p) m) (trim m*c.x) (offset c m u v) := by
    rw [Tile.move_target,Tile.move_target]
    exact (union_subset_union (image_mono left.2.1) (image_mono right.2.1)).trans
      (put.shores (zero_lt_one.trans_le hl.1) (zero_lt_one.trans_le hk.1))
  have lower (x) (hx : x ∈ X.target) : x 0 ≤ offset c m u v - trim m*c.x := by
    rw [Tile.move_target] at hx
    obtain ⟨z,hz,rfl⟩ := hx; exact (put.left _ (left.2.1 hz)).2
  have upper (x) (hx : x ∈ Y.target) : offset c m u v + trim m*c.x ≤ x 0 := by
    rw [Tile.move_target] at hx
    obtain ⟨z,hz,rfl⟩ := hx; exact (put.right _ (right.2.1 hz)).2
  obtain ⟨T,inside,src,mount,finish⟩ := spec.construct (Y := X) (Z := Y) (put.bay big ht ht')
    small left.1 right.1 row lower upper
    (((accept i L).mp left.2.2).move _) (((accept j R).mp right.2.2).move _)
  exact ⟨T,inside,src,mount.pipes,mount.neg,mount.pos,mount.left,mount.right,
    fun fit => (accept q _).mpr (finish fit)⟩

end Atlas

#print axioms Casting.construct
#print axioms Atlas.joins_of_casts

end Diao
end
