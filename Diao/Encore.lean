module

public import Diao.Concert

/-! Close the class of buffered, collared, oriented pieces under both
cuts. For the four-hit cut we protect the *whole* new crossing disk
during the window changes. This gives a primitive piece in the original
drawing, rather than just a piece with the same three counts. -/

@[expose] public section

open Set Function Topology Filter Metric

noncomputable section
namespace Diao.Material

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} {R : C.Route q} {r : ℝ}

namespace Caps.Route.Slice

theorem realize (L : R.Slice r) (safe : g.Buffered p.U) (h : C.Guided) :
    ∃ l k : {w : Material g // w.Ready}, Opened p l.val k.val q ∧
      l.val.size = R.counts false ∧ k.val.size = R.counts true ∧ l.val.U = L.child false := by
  obtain ⟨S⟩ := L.stage
  obtain ⟨start,letters⟩ := S.start h
  obtain ⟨Y⟩ := S.children safe h
  obtain ⟨P⟩ := Y.picture start letters
  exact ⟨⟨_,Y.ready false⟩,⟨_,Y.ready true⟩,Y.opened start P,Y.sizes start P false,
    Y.sizes start P true,Y.child false⟩

lemma kept_disk (L : R.Slice r) {K} (disk : R.E.beyond (2*r) false = K)
    (sub : K ⊆ interior p.U) (keep : L.s.H '' K = K) : L.child false = K := by
  have clear : K \ ⋃ j, interior (L.wide j) = K := by
    refine subset_antisymm sdiff_subset (fun x hx => ⟨hx,fun m => ?_⟩)
    obtain ⟨j,t⟩ := mem_iUnion.mp m
    exact L.outside j (interior_subset t) (interior_subset (sub hx))
  rw [child,disk,clear]
  exact (congrArg (preimage L.s.H) keep.symm).trans (L.s.H.preimage_image K)

end Caps.Route.Slice

theorem ready_openings (g : D.Guard) : Openings {w : Material g | w.Ready} := by
  constructor
  · refine ⟨fun _ => .inl ?_,Caps.initial g,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    simp [start]
  · rintro p ⟨safe,C,collar,h⟩
    refine ⟨C,fun E A along => ?_⟩
    obtain ⟨R,count⟩ := C.divert E A along
    obtain ⟨r,make⟩ := (R.slice safe collar).exists
    obtain ⟨L,_⟩ := make ∅ isClosed_empty (fun _ => .inr (disjoint_empty _)) (empty_subset _)
    obtain ⟨l,k,o,a,b,_⟩ := L.realize safe h
    rw [count] at a b
    exact ⟨l,k,o,a,b⟩
  rintro p ⟨safe,C,collar,h⟩ pos
  obtain ⟨R,right,c,small⟩ := C.circuit safe pos
  have lim : Tendsto (fun x : ℝ => 2*x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_id).tendsto (0:ℝ) (f := fun x : ℝ => 2*x)
  obtain ⟨r,make,s,hs,disk,sub⟩ := ((R.slice safe collar).and
    (eventually_nhdsWithin_of_eventually_nhds (lim.eventually small))).exists
  have closed : IsClosed (g.block c s) :=
    ((isCompact_closedBall _ _).image (g.disk c).emb.continuous).isClosed
  obtain ⟨L,keep⟩ := make _ closed (Caps.buffered_block hs) sub
  obtain ⟨l,k,o,a,_,left⟩ := L.realize safe h
  refine ⟨l,k,o,?_,c,s,⟨hs.1,hs.2.le⟩,left.trans (L.kept_disk disk sub keep)⟩
  have empty : C.pole ⁻¹' R.T.side false = ∅ :=
    eq_empty_of_forall_notMem fun j t => R.T.opposite (right j) t
  change l.val.size.windows = 1
  rw [a,Caps.Route.counts,empty,ncard_empty]

theorem opening : Opening := fun _ _ g => ⟨_,ready_openings g⟩

#print axioms ready_openings
#print axioms opening

end Diao.Material
end
