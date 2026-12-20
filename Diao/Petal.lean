module

public import Diao.Sector

/-!
A disk with prescribed (possibly reversed) rim parametrization. Only
that parametrization and the positions of the ends are given. Reclock
the outermost radial unit to fit a rim at *any* radius in (3,4].
-/

@[expose] public section

open Function Topology Metric
open Set hiding center

noncomputable section
namespace Diao

open Rack Bowl
open Surgery (Sphere)

structure Fringe (D : Diagram) (n : ℕ) (B : Set Sphere) (r : Tape) (k : ℕ) where
  edge : Label n → Sphere
  emb : IsClosedEmbedding edge
  full : range edge = B
  marks : ∀ x, edge x ∈ D.upper '' D.knot ↔ x ∈ range label
  names : ∀ y z, r k y z ↔ ∃ j, y = edge j ∧ z = ⟨n,j⟩

namespace Bowl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {s : ℝ} {n : ℕ} {D : Diagram} {v : Space → ℝ} {r : Tape}

def stretch (s t : ℝ) := min 3 t + (s-3)*max 0 (t-3)

lemma stretch_le {t} (h : t ≤ (3:ℝ)) : stretch s t = t := by
  rw [stretch,min_eq_right h,max_eq_left (sub_nonpos.mpr h),mul_zero,add_zero]

lemma stretch_ge {t} (h : (3:ℝ) ≤ t) : stretch s t = 3+(s-3)*(t-3) := by
  rw [stretch,min_eq_left h,max_eq_right (sub_nonneg.mpr h)]

lemma stretch_zero (s) : stretch s 0 = 0 := stretch_le (by norm_num)

lemma stretch_rim (s) : stretch s rim = s := by rw [stretch_ge (by norm_num [rim])]; norm_num [rim]

lemma stretch_strict (hs : 3 < s) : StrictMono (stretch s) := by
  intro u v lt
  rcases le_total v 3 with h|h
  · rwa [stretch_le h,stretch_le (lt.le.trans h)]
  rw [stretch_ge h]
  rcases lt_or_ge u 3 with k|k
  · rw [stretch_le k.le]
    exact lt_add_of_lt_of_nonneg k (mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr h))
  rw [stretch_ge k]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right lt _) (sub_pos.mpr hs)) _

lemma stretch_depth (hs : 3 < s) (t b) : taper b (stretch s t) = taper b t := by
  rcases le_total t 3 with h|h
  · rw [stretch_le h]
  have m := (stretch_strict hs).monotone h
  rw [stretch_le le_rfl] at m
  rw [taper_end b h,taper_end b m]

lemma stretches (hs : 3 < s) : BijOn (stretch s) (Icc 0 4) (Icc 0 s) := by
  have co : Continuous (stretch s) := by unfold stretch; fun_prop
  have sur := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 4) co.continuousOn
  have maps := (stretch_strict hs).monotone.mapsTo_Icc (a := 0) (b := 4)
  rw [stretch_zero,show stretch s 4 = s from stretch_rim s] at sur maps
  exact ⟨maps,(stretch_strict hs).injective.injOn,sur⟩

theorem radial (hs : 3 < s) {f : E → Sphere} (cf : ContinuousOn f (closedBall 0 s))
    (inj : InjOn f (closedBall 0 s)) (a : Fringe D n (f '' sphere 0 s) r 0)
    (hn : n ≤ 4) (σ : Fin n → Option Bool) (pairs : Pairs σ)
    (ink : ∀ u : Label n → E, Continuous u → (∀ x, ‖u x‖ = 1) → (∀ x, f (s • u x) = a.edge x) →
      D.onSphere v ∩ (f '' closedBall 0 s) ×ˢ univ =
        ⋃ i, (fun t : ℝ => (f (t • u (label i)),taper (σ i) t)) '' Icc 0 s) :
    Nonempty (Disk D v (f '' closedBall 0 s) r) := by
  have sp : 0 < s := by linarith
  let B := closedBall (0:E) s
  let g := B.domRestrict f
  have emb : IsClosedEmbedding g := (continuousOn_iff_continuous_domRestrict.mp cf).isClosedEmbedding
    inj.injective
  have pre (x) : ∃ q : B, g q = a.edge x ∧ ‖(q:E)‖ = s := by
    obtain ⟨p,hp,e⟩ := a.full.subset (mem_range_self x)
    exact ⟨⟨p,sphere_subset_closedBall hp⟩,e,mem_sphere_zero_iff_norm.mp hp⟩
  choose q read size using pre
  have cq : Continuous q := emb.isEmbedding.continuous_iff.mpr
    ((show g ∘ q = a.edge from funext read).symm ▸ a.emb.continuous)
  let u := fun x => s⁻¹ • (q x:E)
  have cu : Continuous u := continuous_const.smul cq.subtypeVal
  have unit (x) : ‖u x‖ = 1 := by
    rw [show u x = s⁻¹ • (q x:E) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr sp),
      size,inv_mul_cancel₀ sp.ne']
  have eq (x) : f (s • u x) = a.edge x := by unfold u; rw [smul_inv_smul₀ sp.ne']; exact read x
  have unique : Injective u := fun x y h => a.emb.injective ((eq x).symm.trans (h ▸ eq y))
  let draw := fun z : Sector n => stretch s z.2 • u z.1
  have co : Continuous draw := by unfold draw stretch; fun_prop
  have mag (z : Sector n) : ‖draw z‖ = stretch s z.2 := by
    rw [show draw z = stretch s z.2 • u z.1 from rfl,norm_smul,unit,mul_one,Real.norm_eq_abs,
      abs_of_nonneg ((stretches hs).mapsTo z.2.property).1]
  have sub (z : Sector n) : draw z ∈ B := by
    rw [mem_closedBall,dist_zero_right,mag]; exact ((stretches hs).mapsTo z.2.property).2
  have all : range draw = B := by
    refine subset_antisymm (range_subset_iff.mpr sub) (fun x hx => ?_)
    obtain ⟨t,ht,value⟩ := (stretches hs).surjOn (show ‖x‖ ∈ Icc 0 s from
      ⟨norm_nonneg x,mem_closedBall_zero_iff.mp hx⟩)
    by_cases hz : x = 0
    · refine ⟨(0,⟨t,ht⟩),?_⟩; simp [draw,value,hz]
    let p := s • ‖x‖⁻¹ • x
    have m : p ∈ sphere 0 s := by
      rw [mem_sphere_zero_iff_norm,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos sp,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),inv_mul_cancel₀
          (norm_ne_zero_iff.mpr hz),mul_one]
    obtain ⟨j,hj⟩ := a.full.symm.subset (mem_image_of_mem f m)
    have d : (q j:E) = p := inj (q j).property (sphere_subset_closedBall m) ((read j).trans hj)
    refine ⟨(j,⟨t,ht⟩),?_⟩
    change stretch s t • (s⁻¹ • (q j:E)) = x
    rw [value,d,show p = s • ‖x‖⁻¹ • x from rfl,inv_smul_smul₀ sp.ne',
      smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]
  refine ⟨⟨n,hn,σ,pairs,f ∘ draw,cf.comp_continuous co sub,by rw [range_comp,all],?_,?_,?_⟩⟩
  · rintro ⟨x,t⟩ ⟨y,w⟩
    constructor
    · intro h
      have m := inj (sub (x,t)) (sub (y,w)) h
      have l := congrArg norm m
      rw [mag,mag] at l
      obtain rfl : t = w := Subtype.ext ((stretch_strict hs).injective l)
      refine ⟨rfl,or_iff_not_imp_left.mpr fun nz => unique ((smul_right_inj ?_).mp m)⟩
      exact fun k => nz ((stretch_strict hs).injective (k.trans (stretch_zero s).symm))
    rintro ⟨h,z⟩
    change t = w at h; subst w
    rcases z with h|h
    · change t.val = 0 at h; simp [draw,h,stretch_zero]
    change x = y at h; rw [h]
  · rw [ink u cu unit eq]
    refine iUnion_congr fun i => ?_
    ext p; constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨w,hw,rfl⟩ := (stretches hs).surjOn ht
      refine ⟨⟨w,hw⟩,Prod.ext rfl (stretch_depth hs w _).symm⟩
    rintro ⟨t,rfl⟩
    exact ⟨_,(stretches hs).mapsTo t.property,Prod.ext rfl (stretch_depth hs t _)⟩
  intro y z
  simp only [a.names,comp_apply,draw,stretch_rim,eq]

#print axioms radial

end Bowl
end Diao
end
