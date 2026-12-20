module

public import Diao.Girdle

/-! The two large sockets are read in opposite directions. Compare
their orientations on the open interval between the outer probes. -/

@[expose] public section

open Function Set Topology Filter

noncomputable section
namespace Diao.Material.Caps.Route.Slice.Stage
open Rack
open Bearing (plain both)

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} {R : C.Route q} {r : ℝ} {L : R.Slice r} (S : L.Stage) (b : Bool)

lemma sample_in (a) {t : ℝ} (m : t ∈ Icc (-1/2:ℝ) (-1/4)) : S.B.sample S.T a t ∈ barrel S.w := by
  obtain ⟨f,_,_,h⟩ := S.B.samples S.T a
  rw [← h t m]; exact (S.B.slate S.T (S.B.ringAt S.T a (f t))).property.1

def readY (t : ℝ) := S.a.y (signed b (2*r)) (azimuth S.w (t*S.w))

lemma ycont : Continuous (S.readY b) := by
  have c : Continuous (fun t => azimuth S.w (t*S.w)) := by unfold azimuth; fun_prop
  exact S.a.cont.comp (continuous_const.prodMk c)

lemma yinc : StrictMono (S.readY b) := by
  have h := S.B.endFace.pos
  exact (S.a.inc _).comp ((azimuth_inc h).comp (show StrictMono (fun t => t*S.w) from
    fun _ _ m => mul_lt_mul_of_pos_right m h))

lemma display_end {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (-1/4)) :
    L.s.H.symm (S.display (S.B.sample S.T (.inl b) t)) = S.chart (signed b (2*r),S.readY b t) := by
  have h : |t*S.w| ≤ S.w/2 := abs_le.mpr (by
    have m := S.B.endFace.pos; constructor <;> nlinarith [ht.1,ht.2])
  exact (S.top _ _ (S.sample_in (.inl b) ht) h).trans (by rw [S.u.tip]; rfl)

private lemma sign_mono {f : ℝ → ℝ} (h : StrictMono f) : StrictMono (fun t => signed b (f (signed b t))) := by
  cases b
  · exact fun _ _ m => neg_lt_neg (h (neg_lt_neg m))
  exact h

lemma long_direction {e : Label (S.lengthAt b) ≃ₜ Plot.Phase}
    (edge : ∀ z, S.endMap b (2*r,e z) = S.long b z) : Bearing.Direct (plain (S.endMap b) e) := by
  obtain ⟨f,inc,_,hit⟩ := S.probe (.inl b)
  let k : Fin (S.lengthAt b+1) := 0
  let Y (t : ℝ) := signed b (S.readY b (signed b t))
  let Z (t : ℝ) := signed b (f (signed b t)) + phase b k
  have c : Continuous Y := by
    have := S.ycont b
    unfold Y signed; split <;> fun_prop
  have m : StrictMono Z := fun _ _ h => add_lt_add_left (sign_mono b inc h) _
  obtain ⟨a,u⟩ := S.bearing.both b
  refine (a.parallel (Bearing.plain_map (S.end_emb b) e) (A := L.hole b none) (x := 2*r) (y := 2*r)
    c (sign_mono b (S.yinc b)) m (s := signed b (-3/8)) ?_).mp (u.mpr S.direct)
  have n : signed b (signed b (-3/8)) ∈ Ioo (-1/2:ℝ) (-1/4) := by rw [signed_twice]; constructor <;> norm_num
  have d : Continuous (signed b) := by unfold signed; split <;> fun_prop
  filter_upwards [d.continuousAt.eventually (isOpen_Ioo.eventually_mem n)] with t h
  refine ⟨?_,Eventually.of_forall fun z => S.chart_side b z.1 (signed b z.2),
    Eventually.of_forall fun z => S.end_side b (z.1,e z.2)⟩
  change S.chart (signed b (2*r),signed b (signed b (S.readY b (signed b t)))) =
    S.endMap b (2*r,e (Z t))
  have z : (Z t : Label (S.lengthAt b)) = clock b 0 (f (signed b t)) := (clock.value _ _ _).symm
  rw [signed_twice,edge,z,S.long_at,hit _ (Ioo_subset_Icc_self h),S.display_end b (Ioo_subset_Icc_self h)]

theorem long_channel : Nonempty (Channel D (L.hole b none) (S.long b)) := by
  obtain ⟨e,h⟩ := S.end_angle b
  refine ⟨_,S.end_emb b,2*r,L.long_room b,S.end_side b,S.end_rim b,e,h,S.long_direction b h,S.long_marks b,?_⟩
  have k : 2*r ∈ Ioo r (3*r) := by constructor <;> linarith [L.slim.pos]
  filter_upwards [isOpen_Ioo.eventually_mem k] with x m z
  exact (S.end_path b m z).trans (S.end_path b k z).symm

#print axioms long_channel

end Diao.Material.Caps.Route.Slice.Stage
end
