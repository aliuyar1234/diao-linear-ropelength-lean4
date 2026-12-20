module

public import Diao.Star
public import Diao.Sprig

/-!
Prescribe one common lift on the knot. On the closed crossing charts it
realizes exactly the two tapers of the terminal model. On all the rest
of the diagram it vanishes. The same lift may be used at every cut.
-/

@[expose] public section

open Function Topology Set Metric

noncomputable section
namespace Diao.Diagram

open Bowl (taper)
open Surgery (Sphere)

variable {D : Diagram} {c : D.crossings}

def Star.square (a : D.Star c) := a.land '' closedBall 0 4

lemma Star.mem_square (a : D.Star c) {b t} (ht : |t| ≤ 4) : D.upper (a.run b t) ∈ a.square := by
  rw [a.axes]
  exact ⟨_,by rwa [mem_closedBall,dist_zero_right,ray_norm],rfl⟩

lemma Star.injective (a : D.Star c) {b b' s t} (h : a.run b s = a.run b' t) :
    b = b' ∧ s = t := by
  have eq := congrArg D.upper h
  rw [a.axes,a.axes] at eq
  obtain ⟨rfl,same|rfl⟩ := ray_eq (a.emb.injective eq)
  · exact ⟨same,rfl⟩
  have ne : a.run false 0 ≠ a.run true 0 := fun e => disjoint_left.mp D.separate (e ▸ a.low) a.high
  cases b <;> cases b' <;> first | exact ⟨rfl,rfl⟩ | exact (ne h).elim | exact (ne h.symm).elim

lemma crossing_in (c : D.crossings) : (c:Space) ∈ D.shadow := by
  obtain ⟨x,hx,e⟩ := c.property
  exact ⟨x,(D.mem_visits.mp hx).1,e⟩

lemma Star.middle (a : D.Star c) (b : Bool) : foot D.d (a.run b 0) = c := by
  have e := a.axes b 0
  rw [show ray b 0 = 0 by cases b <;> rfl,a.origin,D.upper_iff,D.flat (crossing_in c)] at e
  exact e

structure Guard (D : Diagram) where
  disk : ∀ c : D.crossings, D.Star c
  separate : Pairwise (fun i j => Disjoint (disk i).square (disk j).square)

theorem guard (D : Diagram) : Nonempty D.Guard := by
  obtain ⟨U,hu,dis⟩ := (D.finite_crossings.image D.upper).t2_separation
  choose a ha using fun c : D.crossings => D.star c
    ((hu (D.upper c)).2.mem_nhds (hu _).1)
  refine ⟨a,fun i j ne => ?_⟩
  have sub (k : D.crossings) : (a k).square ⊆ U (D.upper k) := by
    rintro _ ⟨p,hp,rfl⟩
    exact ha k p (by rwa [mem_closedBall,dist_zero_right] at hp)
  exact (dis (mem_image_of_mem _ i.property) (mem_image_of_mem _ j.property)
    (fun e => ne (Subtype.ext (D.upper_inj (crossing_in i) (crossing_in j) e)))).mono (sub i) (sub j)

namespace Guard

variable (g : D.Guard)

def core : Set Sphere := ⋃ c, (g.disk c).land '' ball 0 3

theorem opened : IsOpen g.core := isOpen_iUnion fun i => (g.disk i).emb.isOpenMap _ isOpen_ball

structure Lift where
  v : C(Space,ℝ)
  off : ∀ x ∈ D.knot, D.upper x ∉ g.core → v x = 0
  read : ∀ c b t, |t| ≤ 4 → D.press (v ((g.disk c).run b t)) = taper (some b) |t|

private lemma press_taper (D : Diagram) (b : Bool) (t : ℝ) :
    D.press ((taper (some b) t:ℝ)/‖D.d‖) = taper (some b) t := by
  have small : |(taper (some b) t:ℝ)| ≤ 1/2 := by
    have h : Bowl.shade t ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
    cases b <;> simp only [taper,Bowl.crest,abs_le] <;> constructor <;> linarith [h.1,h.2]
  apply Subtype.ext
  rw [press,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr D.nonzero)]
  change _ / max 1 _ = _
  rw [max_eq_left (by linarith),div_one]

theorem lift : Nonempty g.Lift := by
  let _ : Finite D.crossings := D.finite_crossings.to_subtype
  let K := D.knot ∩ (D.upper ⁻¹' g.core)ᶜ
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (D.compact.inter_right
    (g.opened.preimage D.continuous_upper).isClosed_compl)
  let I := Icc (-4:ℝ) 4
  let A := D.crossings × Bool × I
  let p (q : A) := (g.disk q.1).run q.2.1 q.2.2
  let f (q : A) := (taper (some q.2.1) |q.2.2.val|:ℝ) / ‖D.d‖
  have cp : Continuous p := continuous_prod_of_discrete_left.mpr fun i =>
    continuous_prod_of_discrete_left.mpr fun b => ((g.disk i).run b).continuous.comp
      continuous_subtypeVal
  have cf : Continuous f := continuous_prod_of_discrete_left.mpr fun _ =>
    continuous_prod_of_discrete_left.mpr fun b =>
      ((Bowl.cont_taper (some b)).comp continuous_subtypeVal.abs).subtypeVal.div_const _
  have mem (q : A) : D.upper (p q) ∈ (g.disk q.1).square :=
    (g.disk _).mem_square (abs_le.mpr q.2.2.property)
  have inject : Injective p := by
    rintro ⟨i,b,s⟩ ⟨j,b',t⟩ e
    obtain rfl : i = j := by_contra fun n => disjoint_left.mp (g.separate n)
      (mem (i,b,s)) (show D.upper (p (i,b,s)) ∈ _ by rw [e]; exact mem (j,b',t))
    obtain ⟨rfl,h⟩ := (g.disk i).injective e
    exact Prod.ext rfl (Prod.ext rfl (Subtype.ext h))
  have zero (q : A) (h : p q ∈ K) : f q = 0 := by
    have ht : 3 ≤ |q.2.2.val| := by
      by_contra! lt
      refine h.2 (mem_iUnion.mpr ⟨q.1,ray q.2.1 q.2.2,?_,((g.disk _).axes _ _).symm⟩)
      rwa [mem_ball,dist_zero_right,ray_norm]
    simp [f,Bowl.taper_end _ ht,Rack.center]
  let P : K ⊕ A → Space := Sum.elim Subtype.val p
  let F : K ⊕ A → ℝ := Sum.elim (fun _ => 0) f
  have equal (u w) (e : P u = P w) : F u = F w := by
    rcases u with x|q <;> rcases w with y|r
    · rfl
    · exact (zero r ((show x.val = p r from e) ▸ x.property)).symm
    · exact zero q ((show p q = y.val from e).symm ▸ y.property)
    exact congrArg f (inject e)
  obtain ⟨v,hv⟩ := extend_fibres P (continuous_subtypeVal.sumElim cp) F
    (continuous_const.sumElim cf) equal
  refine ⟨v,fun x hx off => hv (.inl ⟨x,hx,off⟩),?_⟩
  intro i b t ht
  have q := hv (.inr (i,b,⟨t,abs_le.mp ht⟩))
  change v ((g.disk i).run b t) = (taper (some b) |t|:ℝ)/‖D.d‖ at q
  rw [q,press_taper]

variable {g} (h : g.Lift)

theorem Lift.keeps : D.KeepsOver h.v := by
  intro x hx y hy e lt
  have lo : x ∈ D.under := ⟨hx,y,hy,e,lt⟩
  have hi : y ∈ D.over := ⟨hy,x,hx,e.symm,lt⟩
  let c : D.crossings := ⟨foot D.d x,D.signs.1.mapsTo lo⟩
  have a : x = (g.disk c).run false 0 := D.signs.1.injOn lo (g.disk c).low
    ((g.disk c).middle false).symm
  have b : y = (g.disk c).run true 0 := D.signs.2.injOn hi (g.disk c).high
    (e.symm.trans ((g.disk c).middle true).symm)
  apply D.press_strict.lt_iff_lt.mp
  rw [a,b,h.read _ _ _ (by norm_num),h.read _ _ _ (by norm_num)]
  change (taper (some false) |0|:ℝ) < (taper (some true) |0|:ℝ)
  norm_num [Bowl.taper_back,Bowl.crest,taper,Bowl.shade]

theorem Lift.ink (c : D.crossings) (p : Grid) (hp : ‖p‖ ≤ 4) (u : Surgery.Axis) :
    ((g.disk c).land p,u) ∈ D.onSphere h.v ↔
      ∃ b t, ray b t = p ∧ taper (some b) |t| = u := by
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨a,b⟩ := Prod.mk.inj e
    obtain ⟨i,t,rfl⟩ := (g.disk c).only x hx p hp a
    have eq := (g.disk c).emb.injective (((g.disk c).axes i t).symm.trans a)
    rw [← eq,ray_norm] at hp
    exact ⟨i,t,eq,(h.read c i t hp).symm.trans b⟩
  rintro ⟨b,t,rfl,rfl⟩
  rw [ray_norm] at hp
  exact ⟨_,(g.disk c).covers b t hp,Prod.ext ((g.disk c).axes b t) (h.read c b t hp)⟩

theorem Lift.isotopic : Isotopic D.knot (D.resolution h.v) :=
  D.isotopic_resolution h.v.continuous.continuousOn h.keeps

#print axioms guard
#print axioms lift
#print axioms Lift.keeps
#print axioms Lift.ink
#print axioms Lift.isotopic

end Guard
end Diao.Diagram
end
