module

public import Diao.Beads
public import Diao.Dial

/-!
Keep the planar coordinates on the score fixed. First let the depth
used to *locate* a bead decrease to zero in the terminal annulus; the
actual signed depth is not changed. Simultaneously interpolate between
the requested reading and the one in the two-dimensional model.
-/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao.Score

open Rack

variable {R : ℕ} {h : Gate → ℕ} {s : Score h R}

def fade (u : Depth) (t : unitInterval) : Depth := ⟨(1-(t:ℝ))*u,by
  have a := sub_nonneg.mpr t.property.2
  exact ⟨by nlinarith [u.property.1,t.property.1],by nlinarith [u.property.2,t.property.1]⟩⟩

lemma fade_zero (u) : fade u 0 = u := Subtype.ext (by simp [fade])
lemma fade_one (u) : fade u 1 = center := Subtype.ext (by simp [fade,center])
lemma fade_mid (t) : fade center t = center := Subtype.ext (by simp [fade,center])

structure Tune (s : Score h R) where
  slide : ∀ i, C(unitInterval × Label (s.count i),Label (s.count i))
  bij : ∀ i t, Bijective fun x => slide i (t,x)
  start : ∀ i x, slide i (0,x) = x
  fixed : ∀ i t j, slide i (t,label j) = label j

namespace Tune

variable (w : s.Tune)

def travel (g) (i : s.Members g) : C(Cuff (s.count i.val) × unitInterval,s.socket g) where
  toFun p := (s.bead g ⟨i,w.slide _ (p.2,p.1.1),fade p.1.2 p.2⟩).1
  continuous_toFun := by
    refine ((s.base_cont i.val).comp (((w.slide _).continuous.comp
      (continuous_snd.prodMk continuous_fst.fst)).prodMk ?_)).subtype_mk _
    exact (((continuous_const.sub continuous_snd.subtypeVal).mul
      continuous_fst.snd.subtypeVal)).subtype_mk _

def motion (g) : C(s.Beads g,C(unitInterval,s.socket g)) where
  toFun z := (w.travel g z.1).curry z.2
  continuous_toFun := continuous_sigma_iff.mpr fun i => (w.travel g i).curry.continuous

def turn (g) : C((s.socket g × Depth) × unitInterval,s.socket g) :=
  ContinuousMap.uncurry ((w.motion g).comp (s.beads g).symm.toContinuousMap)

theorem apply (i x u t) :
    w.turn _ ((s.joint i (x,u),u),t) = s.joint i (w.slide i (t,x),fade u t) := by
  let z : s.Beads (s.gate i) := ⟨⟨i,rfl⟩,x,u⟩
  change w.motion _ ((s.beads _).symm (s.beads _ z)) t = _
  rw [Homeomorph.symm_apply_apply]; rfl

theorem reindex (g p u t) {i x} (hit : (p : s.socket g).val = s.base i (x,u)) :
    (w.turn g ((p,u),t)).val = s.base i (w.slide i (t,x),fade u t) := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp p.property
  obtain ⟨y,eq⟩ := (s.base_range j.val u).symm.subset hj
  have same := s.base_index _ _ (eq.trans hit)
  have eg : g = s.gate i := j.property.symm.trans (congrArg s.gate same)
  subst g
  rw [show p = s.joint i (x,u) from Subtype.ext hit,w.apply]; rfl

theorem bijective (g u t) : Bijective fun p => w.turn g ((p,u),t) := by
  constructor
  · rintro ⟨p,hp⟩ ⟨q,hq⟩ eq
    obtain ⟨i,ip⟩ := mem_iUnion.mp hp
    obtain ⟨j,jq⟩ := mem_iUnion.mp hq
    obtain ⟨x,hx⟩ := (s.base_range i.val u).symm.subset ip
    obtain ⟨y,hy⟩ := (s.base_range j.val u).symm.subset jq
    have e := congrArg Subtype.val eq
    dsimp only at e
    rw [w.reindex g _ u t hx.symm,w.reindex g _ u t hy.symm] at e
    obtain rfl : i = j := Subtype.ext (s.base_index _ _ e)
    obtain rfl : x = y := (w.bij i.val t).1 (s.base_inj _ _ e)
    exact Subtype.ext (hx.symm.trans hy)
  rintro ⟨p,hp⟩
  obtain ⟨i,ip⟩ := mem_iUnion.mp hp
  obtain ⟨x,hx⟩ := (s.base_range i.val (fade u t)).symm.subset ip
  obtain ⟨y,rfl⟩ := (w.bij _ t).2 x
  let q := (s.bead g ⟨i,y,u⟩).1
  exact ⟨q,Subtype.ext ((w.reindex g q u t (i := i.val) (x := y) rfl).trans hx)⟩

def deform : Flanges.Deform s.socket s.sketch where
  reindex := w.turn
  bij := w.bijective
  start g p u := by
    obtain ⟨i,ip⟩ := mem_iUnion.mp p.property
    obtain ⟨x,hx⟩ := (s.base_range i.val u).symm.subset ip
    apply Subtype.ext; rw [w.reindex g p u 0 hx.symm,w.start,fade_zero]; exact hx
  move g p t := by
    obtain ⟨i,ip⟩ := mem_iUnion.mp p.property
    obtain ⟨x,hx⟩ := (s.base_range i.val center).symm.subset ip
    rw [w.reindex g p center t hx.symm,fade_mid,← hx,s.base_mark,s.base_mark]
    constructor
    · rintro ⟨j,e⟩
      exact ⟨j,(w.bij i.val t).1 ((w.fixed _ t j).trans e)⟩
    rintro ⟨j,rfl⟩; exact ⟨j,(w.fixed _ t j).symm⟩

theorem end_eq (i) (x u) :
    w.deform.turn (s.terminal i (x,u)) =
      (s.terminal i (w.slide i (1,x),center) |>.1,u) := by
  change (Flanges.collar s.socket _ (w.turn _ ((s.joint i (x,u),u),1)) 1,u) = _
  rw [w.apply,fade_one]; rfl

def rename (i) : Cuff (s.count i) ≃ Cuff (s.count i) :=
  Equiv.prodCongr (Equiv.ofBijective _ (w.bij i 1)) (Equiv.refl _)

end Tune

def Oriented (α : s.Reading) := ∀ a, Sense (s.forward a) (s.gapAt a) (α a)

theorem tune {α β : s.Reading} (a : Oriented (s := s) α) (b : Oriented (s := s) β) :
    ∃ w : s.Tune, ∀ i z, s.token β i (w.rename i z) = s.token α i z := by
  choose f bij start final fixed using fun i => (a i).slide (b i)
  let w : s.Tune := {
    slide := fun i => match i with
      | .inl i => f i
      | .inr _ => ContinuousMap.snd
    bij := by rintro (i|j) t; exact bij i t; exact bijective_id
    start := by rintro (i|j) x; exact start i x; rfl
    fixed := by rintro (i|j) t k; exact fixed i t k; rfl }
  refine ⟨w,?_⟩
  rintro (i|j) ⟨x,u⟩
  · exact congrArg (Sigma.mk (s.P.count i)) (final i x u)
  rfl

#print axioms Tune.end_eq
#print axioms tune

end Diao.Score
end
