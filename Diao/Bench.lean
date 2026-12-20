module

public import Diao.Stock

/-!
A join below the volume cutoff. Both children are given in coordinates
relative to their own supporting planes. Translate those planes to ±G,
construct the join, and translate the new supporting plane back to zero.
There is no rescaling of any mark or of the thickness parameter.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

variable {i : Bool} {X Y : Tile} {d δ D G b : ℝ}

lemma Lineup.unanchor (q : Lineup) (b : Box) (i : Bool) :
    (q.front b i).move (Diao.anchor b i).symm = q.front (cube 0) i := by
  rw [← q.anchor b i]
  refine Boundary.compare ?_ ?_
  · intro x
    have e := Boundary.offset ((q.front (cube 0) i).move (Diao.anchor b i))
      (Diao.anchor b i).symm (Diao.anchor b i x)
    rw [AffineIsometryEquiv.symm_apply_apply] at e
    exact e.trans (Boundary.offset _ _ _)
  intro x y; simp only [Boundary.move,AffineIsometryEquiv.symm_symm,
    AffineIsometryEquiv.symm_apply_apply]

lemma Tile.Behind.of_cube (h : X.target ⊆ (cube b).region) (hb : 0 ≤ b) (i : Bool) :
    (X.move (anchor (cube b) i).symm).Behind i b := by
  intro x hx
  rw [Tile.move_target] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨x,rfl⟩ := (anchor (cube b) i).surjective y
  rw [AffineIsometryEquiv.symm_apply_apply]
  have a := h hy
  rw [anchor,shift_at] at a
  change |signed i (b/2)+x 0| ≤ b/2 ∧ |x 1| ≤ b/2 ∧ |x 2| ≤ b/2 at a
  rw [abs_le] at a
  refine ⟨?_,by linarith,by linarith⟩
  cases i <;> simp [signed] at a ⊢ <;> constructor <;> linarith

structure Bench (D G d b : ℝ) : Prop where
  large : 1 ≤ D
  wide : 1000*D ≤ G
  span : 0 ≤ d
  space : 2*d+8*G ≤ b

namespace Bench

variable (h : Bench D G d b)

include h

lemma bay : Bay (cube b) D G 0 := by
  obtain ⟨large,wide,span,space⟩ := h
  exact ⟨large,wide,by dsimp [cube]; linarith,by rw [abs_zero]; dsimp [cube]; linarith,
    by dsimp [cube]; linarith,by dsimp [cube]; linarith⟩

lemma place (fit : X.Behind (!i) d) :
    (X.move (shift (signed i G))).target ⊆ insideRow (cube b) D G 0 ∧
    ∀ x ∈ (X.move (shift (signed i G))).target, G ≤ signed i (x 0) := by
  rw [Tile.move_target]
  obtain ⟨large,wide,span,space⟩ := h
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨⟨lo,hi⟩,y,z⟩ := fit _ hx
    rw [shift_at]
    change G ≤ |signed i G + x 0-0| ∧ |signed i G + x 0| ≤ b/2-G ∧
      |x 1| ≤ b/2-1000*D ∧ |x 2| ≤ b/2-1000*D
    rw [sub_zero,abs_le]
    refine ⟨?_,?_,by linarith,by linarith⟩
    · cases i <;> simp only [Bool.not_false,Bool.not_true,signed,ite_true,Bool.false_eq_true,
        ite_false] at hi ⊢
      · exact le_trans (by linarith) (neg_le_abs _)
      exact le_trans (by linarith) (le_abs_self _)
    cases i <;> simp [signed] at lo hi ⊢ <;> constructor <;> linarith
  rintro _ ⟨x,hx,rfl⟩
  have a := (fit x hx).1.2
  change G ≤ signed i (signed i G + x 0)
  cases i <;> simp [signed] at a ⊢ <;> linarith

lemma region : insideRow (cube b) D G 0 ⊆ (cube b).region := by
  rintro x ⟨_,hx,hy,hz⟩
  exact ⟨hx.trans (sub_le_self _ (by linarith [h.wide,h.large])),
    hy.trans (sub_le_self _ (by linarith [h.large])),hz.trans (sub_le_self _ (by linarith [h.large]))⟩

theorem join {C U : Set Space} {J K : Boundary} {Q : Lineup}
    (spec : Casting C U X.src Y.src (Q.front (cube b) i)
      (J.move (shift (-G))) (K.move (shift G)) (cube b) (cube b) D G 0)
    (small : δ ≤ 1/130) (sep : Disjoint X.src Y.src) (spot : X.RigidSpot)
    (l : X.Behind true d) (r : Y.Behind false d)
    (cl : Secants (X.trace C) δ δ) (cr : Secants (Y.trace C) δ δ)
    (lf : X.Shows C δ J) (rf : Y.Shows C δ K) :
    ∃ T : Tile, T.src = U ∧ T.RigidSpot ∧ T.Behind i b ∧ Secants (T.trace C) δ δ ∧
      T.Shows C δ (Q.front (cube 0) i) := by
  let Z := X.move (shift (-G))
  let W := Y.move (shift G)
  obtain ⟨lz,lo⟩ := h.place (i := false) l
  obtain ⟨rw,hi⟩ := h.place (i := true) r
  have upper (x) (hx : x ∈ Z.target) : x 0 ≤ 0-G := by
    have a : G ≤ -x 0 := lo x hx
    linarith
  have lower (x) (hx : x ∈ W.target) : 0+G ≤ x 0 := by rw [zero_add]; exact hi x hx
  have pair : Z.Fits W := by
    refine Tile.Fits.disjoint sep (disjoint_left.mpr ?_)
    intro x hx hy; linarith [upper _ hx,lower _ hy,h.large,h.wide]
  have row : Z.target ∪ W.target ⊆ insideRow (cube b) D G 0 := union_subset lz rw
  obtain ⟨T,sub,src,mount,finish⟩ := spec.construct (Y := Z) (Z := W) h.bay (δ := δ)
    (by linarith) rfl rfl row upper lower (lf.move _) (rf.move _)
  let V := Tile.weld (pair.attach mount.left mount.right)
  let F := (cube b).restore (cube b)
  have contained : (V.move F).target ⊆ (cube b).region := by
    have inside : V.target ⊆ (cube b).region := by
      unfold V; rw [Tile.weld_target,Tile.weld_target]
      exact union_subset (row.trans h.region) sub
    rw [Tile.move_target]
    have first : (cube b).First (cube b) := ⟨.inl rfl,le_rfl,le_rfl⟩
    exact (image_mono inside).trans first.restore_maps.image_subset
  have ok := (finish pair).move (anchor (cube b) i).symm
  rw [Q.unanchor] at ok
  have germ : V.RigidSpot := ((spot.move _).weld pair).weld _
  refine ⟨(V.move F).move (anchor (cube b) i).symm,src,(germ.move _).move _,
    .of_cube contained (by linarith [h.space,h.span,h.large,h.wide]) i,?_,ok⟩
  rw [Tile.move_trace,Tile.move_trace]
  apply Secants.rigid
  apply Secants.rigid
  unfold V; rw [Tile.weld_trace,Tile.weld_trace]
  refine join_secants small le_rfl (by linarith [h.wide,h.large])
    (fun x hx => upper _ (Z.trace_sub _ hx)) (fun x hx => lower _ (W.trace_sub _ hx))
    mount.neg mount.pos ?_ ?_ mount.pipes
  · rw [Tile.move_trace]; exact cl.rigid _
  rw [Tile.move_trace]; exact cr.rigid _

end Bench

#print axioms Tile.Behind.of_cube
#print axioms Bench.place
#print axioms Bench.join

end Diao
end
