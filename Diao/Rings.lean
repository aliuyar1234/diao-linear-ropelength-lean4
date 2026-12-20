module

public import Diao.Buffer

/-! A cylindrical chart in a punctured square. All its negative caps
are exactly concentric closed squares, including their centres. -/

@[expose] public section

open Function Set Topology Metric Filter TauCeti
open scoped Pointwise

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)
open Diagram (Grid)

theorem disk_side {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {f : X → Sphere} (emb : IsOpenEmbedding f) {s : ℝ} (pos : 0 < s) {A : Seam}
    (rim : f '' sphere 0 s = A.J) {b : Bool}
    (hit : (f '' ball 0 s ∩ A.side b).Nonempty) : f '' ball 0 s = A.side b := by
  have op := emb.isOpenMap (ball 0 s) isOpen_ball
  have cl : closure (f '' ball 0 s) ⊆ f '' closedBall 0 s := closure_minimal
    (image_mono ball_subset_closedBall) ((isCompact_closedBall _ _).image emb.continuous).isClosed
  refine Region.eq ⟨op,(isConnected_ball pos).image _ emb.continuous.continuousOn,?_,?_⟩ (A.reg b) hit
  · rintro _ ⟨x,h,rfl⟩ m
    exact (mem_ball.mp h).ne (mem_sphere.mp (emb.injective.mem_set_image.mp (rim.symm.subset m)))
  rw [op.frontier_eq,← rim,← closedBall_sdiff_ball,image_sdiff emb.injective]
  exact sdiff_subset_sdiff_left cl

abbrev DialSquare := Phase ≃ₜ sphere (0:Grid) 1

theorem square_angle : Nonempty DialSquare := by
  have j := Paint.cell (isCompact_closedBall (0:Grid) 1) (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.mpr one_pos)
  rw [frontier_closedBall _ one_ne_zero] at j
  obtain ⟨e⟩ := isJordanCurve_iff.mp j
  exact ⟨(AddCircle.homeomorphCircle one_ne_zero).trans e.symm⟩

def scale (s x : ℝ) := Real.exp (x + Real.log s)

lemma scale_pos (s x) : 0 < scale s x := Real.exp_pos _

lemma scale_zero {s} (h : 0 < s) : scale s 0 = s := by rw [scale,zero_add,Real.exp_log h]

lemma scale_strict (s) : StrictMono (scale s) := fun _ _ h => Real.exp_lt_exp.mpr (add_lt_add_left h _)

@[fun_prop] lemma scale_cont (s) : Continuous (scale s) := by unfold scale; fun_prop

structure Rings (f : Grid → Sphere) (s : ℝ) (u : DialSquare) where
  T : Seam
  E : Equator T
  rule : ∀ x y, E.f (x,y) = f (scale s x • (u y).val)

namespace Rings
variable {f : Grid → Sphere} {s : ℝ} {u : DialSquare}

theorem exists_for (h : IsOpenEmbedding f) (s : ℝ) (u : DialSquare) : Nonempty (Rings f s u) := by
  let e := (Homeomorph.addRight (Real.log s)).trans Real.expOrderIso.toHomeomorph
  let b := ((Homeomorph.prodComm _ _).trans (u.prodCongr e)).trans (homeomorphUnitSphereProd Grid).symm
  obtain ⟨T,E,d⟩ := Equator.of_embedding (h.comp (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    b.isOpenEmbedding))
  exact ⟨T,E,fun x y => by rw [d]; rfl⟩

variable (R : Rings f s u)

lemma norm (x y) : ‖scale s x • (u y).val‖ = scale s x := by
  rw [norm_smul,mem_sphere_zero_iff_norm.mp (u y).property,mul_one,Real.norm_eq_abs,abs_of_pos (scale_pos _ _)]

lemma rim (x) : f '' sphere 0 (scale s x) = range (fun y => R.E.f (x,y)) := by
  refine subset_antisymm ?_ (range_subset_iff.mpr fun y => ⟨_,mem_sphere_zero_iff_norm.mpr (norm x y),
    (R.rule _ _).symm⟩)
  rintro _ ⟨p,m,rfl⟩
  have pos := scale_pos s x
  have a : (scale s x)⁻¹ • p ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,mem_sphere_zero_iff_norm.mp m,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  obtain ⟨y,e⟩ := u.surjective ⟨_,a⟩
  exact ⟨y,by dsimp only; rw [R.rule,e]; exact congrArg f (smul_inv_smul₀ pos.ne' p)⟩

lemma inner (h : IsOpenEmbedding f) : R.T.side false = f '' ball 0 (scale s 0) := by
  refine (disk_side h (scale_pos _ _) ((R.rim 0).trans R.E.wall) ?_).symm
  exact ⟨R.E.f (-1,0),⟨_,mem_ball_zero_iff.mpr (by rw [norm]; exact scale_strict _ (by norm_num)),
    (R.rule _ _).symm⟩,(R.E.side _ _).mpr (by norm_num [signed])⟩

lemma disk (h : IsOpenEmbedding f) (r : ℝ) : R.E.beyond r false = f '' closedBall 0 (scale s (-r)) := by
  have rim := (R.rim (-r)).trans (R.E.level_zero _).symm
  have m : (f '' ball 0 (scale s (-r)) ∩ (R.E.level (-r)).side false).Nonempty := by
    refine ⟨R.E.f (-r-1,0),⟨_,mem_ball_zero_iff.mpr ?_,(R.rule _ _).symm⟩,?_⟩
    · rw [norm]; exact scale_strict _ (by linarith)
    rw [R.E.level_side]; simp [signed]
  have cl := (R.E.disk_region r false).closed
  rw [← cl.closure_eq,closure_eq_interior_union_frontier,R.E.inside,R.E.on_rim,
    ← ball_union_sphere,image_union,disk_side h (scale_pos _ _) rim m,R.rim]; rfl

#print axioms disk

end Rings
end Diao.Plot
end
