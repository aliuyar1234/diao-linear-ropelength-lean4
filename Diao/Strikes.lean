module

public import Diao.Indentation

/-! The exact ordinary toll, with transverse coordinates. Compactness
excludes extra intersections away from the vertex germs, including
along any arcs that were contained in the original wall. -/

@[expose] public section

open Function Set Filter Topology

noncomputable section
namespace Diao.Plot.Relief
open Surgery (Sphere)
open Diagram (Grid)

variable {A : Seam} {I : Type} {S : Strings I} {W : Set Sphere} {B : Adapted A S}
  {H : Relief B W} {u : Entries A S W}

namespace Strike
variable (a : Strike H u)

lemma pin : B.line (0,a.y) ∈ S.X \ W := a.join.symm ▸
  (show S.foot u.val ∈ S.X \ W from ⟨S.foot_mem _,u.property.1.2⟩)

lemma flat : ∀ᶠ y : ℝ in 𝓝 a.y, H.h y = H.h a.y :=
  (AddCircle.continuous_mk' (1:ℝ)).continuousAt.eventually (H.flat _ a.pin)

lemma exact_loc : ∀ᶠ q in 𝓝 ((0,a.y) : Grid), B.line (H.aim q) ∈ S.middle u.val.2 →
    a.loc q.1 = q.2 := by
  filter_upwards [H.cont_aim.continuousAt.eventually (by rw [aim_zero]; exact a.germ),
    continuous_snd.continuousAt.eventually a.flat] with q e k h
  simpa only [aim,shear,k,neg_sub,sub_zero,loc] using (e.mp h).2.symm

lemma realizes {V : Set Sphere} (m : V ∈ 𝓝 (S.foot u.val)) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), a.loc d ∈ Ioo (0:ℝ) 1 ∧ H.line d (0,a.loc d) ∈ V ∧
      ∀ᶠ q in 𝓝 ((0,a.loc d) : Grid), H.line d q ∈ S.middle u.val.2 ↔ q.2 = a.loc d - a.v*q.1 := by
  have pos := (H.nonneg _).lt_of_ne (fun k => a.pin.2 ((H.zero a.y).mp k.symm))
  have loc : Continuous a.loc := by unfold Strike.loc; fun_prop
  have loc0 : a.loc 0 = a.y := by simp [Strike.loc]
  let f d := H.aim (d,a.loc d)
  have c : Continuous f := H.cont_aim.comp (continuous_id.prodMk loc)
  have z : f 0 = (0,a.y) := by simp [f,loc0]
  have n : ∀ᶠ q in 𝓝 ((0,a.y) : Grid), q.1 < 0 →
      (B.line q ∈ S.middle u.val.2 ↔ q.2 = a.y + a.v*(-q.1)) :=
    a.germ.mono fun _ k l => k.trans (and_iff_right l)
  rw [eventually_nhdsWithin_iff]
  have near := (isOpen_Ioo.eventually_mem a.place).and a.flat.eventually_nhds
  filter_upwards [loc.continuousAt.eventually (by rw [loc0]; exact near),
    c.continuousAt.eventually (by rw [z]; exact n.eventually_nhds),
    (B.cont.comp c).continuousAt.preimage_mem_nhds (by rw [comp_apply,z,a.join]; exact m)]
    with d here eq inV hd
  refine ⟨here.1,inV,?_⟩
  have neg : (H.shear d (0,a.loc d)).1 < 0 := by
    change 0-d*H.h (a.loc d) < 0
    rw [here.2.self_of_nhds]; exact sub_lt_self _ (mul_pos hd pos)
  filter_upwards [(H.cont_shear d).continuousAt.eventually eq,
    (continuous_fst.comp (H.cont_shear d)).continuousAt.eventually (eventually_lt_nhds neg),
    continuous_snd.continuousAt.eventually here.2] with q germ l flat
  refine (germ l).trans ?_
  change q.2 = a.y + a.v*(-(q.1-d*H.h q.2)) ↔ q.2 = _
  rw [flat,Strike.loc]; ring_nf

end Strike

variable [Finite I] (H) (a : ∀ u, Strike H u)

theorem exhausted : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ y ∈ Icc (0:ℝ) 1,
    H.line d (0,y) ∉ W → H.line d (0,y) ∈ S.trace → ∃ u, (a u).loc d = y := by
  rw [eventually_nhdsWithin_iff]
  suffices ∀ᶠ d in 𝓝 (0:ℝ), ∀ y ∈ Icc (0:ℝ) 1, 0 < d → H.line d (0,y) ∉ W →
      H.line d (0,y) ∈ S.trace → ∃ u, (a u).loc d = y from
    this.mono fun _ m hd y hy => m y hy hd
  refine uniform isCompact_Icc ?_
  intro y hy
  let x := B.line (0,y)
  have j : x ∈ A.J := (B.at_wall _).mpr rfl
  have ev := Strings.approach_wall j B.along
  have c := B.cont.comp H.cont_aim
  have k : ∀ᶠ q in 𝓝 ((0,y) : Grid), ∀ u, S.foot u = x →
      0 < q.1 → H.line q.1 (0,q.2) ∉ W → H.line q.1 (0,q.2) ∈ S.middle u.2 →
      S.middle u.2 ⊆ A.side false → ∃ v, (a v).loc q.1 = q.2 := by
    refine eventually_all.mpr fun u => ?_
    by_cases e : S.foot u = x
    · have p : x ∈ S.X := e ▸ S.foot_mem _
      have ymem := inner hy p
      by_cases m : x ∈ W
      · filter_upwards [H.near_pole ymem m p] with q h _ d n l _
        exact (h d n (mem_iUnion.mpr ⟨_,l.1⟩)).elim
      by_cases t : S.middle u.2 ⊆ A.side false
      · let v : Entries A S W := ⟨u,⟨e.symm ▸ j,e.symm ▸ m⟩,t⟩
        have eq : (a v).y = y := (Prod.mk.inj
          (B.line_inj (a v).place ymem ((a v).join.trans e))).2
        have germ := (a v).exact_loc
        rw [eq] at germ
        exact germ.mono fun _ l _ _ _ h _ => ⟨v,l h⟩
      exact Eventually.of_forall fun _ _ _ _ _ h => (t h).elim
    exact Eventually.of_forall fun _ n => (e n).elim
  filter_upwards [c.continuousAt.eventually (by rw [comp_apply,aim_zero]; exact ev),k]
    with q h l d n t
  obtain ⟨u,m,s⟩ := h (H.forced d n) t
  exact l u m.1 d n s m.2

def Transverse (F : Grid → Sphere) (K : Set Sphere) (y : ℝ) :=
  ∃ v : ℝ, ∀ᶠ q in 𝓝 ((0,y) : Grid), F q ∈ K ↔ q.2 = y + v*q.1

theorem ordinary : ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ f : Entries A S W → ℝ, Injective f ∧
    (∀ u, f u ∈ Ioo (0:ℝ) 1 ∧ H.line d (0,f u) ∉ S.X ∧ Transverse (H.line d) S.trace (f u)) ∧
    ∀ y ∈ Icc (0:ℝ) 1, H.line d (0,y) ∉ W → H.line d (0,y) ∈ S.trace → y ∈ range f := by
  obtain ⟨U,op,dis⟩ := S.fin.t2_separation
  let a (v) := Classical.choice (H.planned v)
  have ev := eventually_all.mpr fun u => (a u).realizes ((op _).2.mem_nhds (op _).1)
  filter_upwards [ev,H.exhausted a] with d k all
  let f u := (a u).loc d
  have hit (u) : H.line d (0,f u) ∈ S.middle u.val.2 :=
    ((k u).2.2.self_of_nhds).mpr (by simp)
  refine ⟨f,?_,?_,all⟩
  · intro u v e
    have same : S.foot u.val = S.foot v.val := by_contra fun n => disjoint_left.mp
      (dis (S.foot_mem _) (S.foot_mem _) n) (k u).2.1 (by change H.line d (0,f u) ∈ _; rw [e]; exact (k v).2.1)
    let x : S.entrants (S.foot v.val) (A.side false) := ⟨u.val,same,u.property.2⟩
    let y : S.entrants (S.foot v.val) (A.side false) := ⟨v.val,rfl,v.property.2⟩
    have eq : x = y := Strings.entrant_unique (hit u) (by rw [e]; exact hit v)
    exact Subtype.ext (show x.val = y.val from congrArg Subtype.val eq)
  intro u
  refine ⟨(k u).1,S.off _ (hit u),-(a u).v,?_⟩
  have c : Continuous (H.line d) := B.cont.comp (H.cont_shear d)
  filter_upwards [c.continuousAt.eventually (Strings.line_germ (hit u)),(k u).2.2] with q h l
  exact h.trans (by simpa only [f,neg_mul,sub_eq_add_neg] using l)

#print axioms ordinary

end Diao.Plot.Relief
end
