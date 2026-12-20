module

public import Diao.Slope

/-! The arms that run along the wall are also linear in the same
coordinates. Lifting their angular parameters gives an actual one-sided
interval, rather than just a sequence of points approaching the pole. -/

@[expose] public section

open Function Set Filter Topology

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)
open Diagram (Grid)

variable {A : Seam} {I : Type} {S : Strings I} {y : ℝ} {x z : Sphere} {L : Set Sphere}

lemma Seam.going (h : A.Along S) (i) : S.L i ⊆ A.J ∨ ∃ b, S.middle i ⊆ A.side b := by
  rcases h i with a|a
  · exact .inl a
  obtain ⟨w,m⟩ := S.middle_nonempty i
  rcases A.all (a m) with u|u
  · exact .inr ⟨_,A.near _ h m.1 u⟩
  exact .inr ⟨_,A.near _ h m.1 u⟩

namespace Equator

variable (B : Equator A)

private lemma lift {p : Path x z} (sub : range p ⊆ A.J) (eq : B.line (0,y) = x) :
    ∃ F : C(unitInterval,ℝ), F 0 = y ∧ ∀ t, B.line (0,F t) = p t := by
  let f (s) := B.f (0,s)
  have c : Continuous f := B.emb.continuous.comp (continuous_const.prodMk continuous_id)
  have e := (c.isClosedEmbedding B.angular_inj).isEmbedding
  let G (t : unitInterval) := (⟨p t,B.wall.symm.subset (sub (mem_range_self t))⟩ : range f)
  let g : C(unitInterval,Phase) := ⟨e.toHomeomorph.symm ∘ G,
    e.toHomeomorph.symm.continuous.comp (p.continuous.subtype_mk _)⟩
  have act (t) : f (g t) = p t := congrArg Subtype.val (e.toHomeomorph.apply_symm_apply (G t))
  have h : g 0 = (y : Phase) := e.injective ((act 0).trans (p.source.trans eq.symm))
  have cov := AddCircle.isCoveringMap_coe (1:ℝ)
  exact ⟨_,cov.liftPath_zero g y h,fun t => (congrArg f (congrFun (cov.liftPath_lifts g y h) t)).trans
    (act t)⟩

theorem tangent (a : Edge x z L) (sub : L ⊆ A.J) (hy : y ∈ Ioo (0:ℝ) 1)
    (eq : B.line (0,y) = x) : ∃ b, ∀ᶠ q in 𝓝 ((0,y) : Grid),
    B.line q ∈ L \ {x,z} ↔ q.1 = 0 ∧ 0 < signed b (q.2-y) := by
  obtain ⟨p,_,ip,_,_,rfl⟩ := a
  obtain ⟨F,start,act⟩ := B.lift sub eq
  have inj : Injective F := fun t u h => ip ((act t).symm.trans ((congrArg
    (fun v => B.line (0,v)) h).trans (act u)))
  obtain ⟨b,mono⟩ : ∃ b, StrictMono (fun t => signed b (F t-y)) := by
    rcases F.continuous.strictMono_of_inj inj with h|h
    · exact ⟨true,fun _ _ k => sub_lt_sub_right (h k) _⟩
    exact ⟨false,fun _ _ k => neg_lt_neg (sub_lt_sub_right (h k) _)⟩
  let f t := signed b (F t-y)
  have cf : Continuous f := (sign_cont _).comp (F.continuous.sub continuous_const)
  have zero : f 0 = 0 := by cases b <;> simp [f,start,signed]
  have ev : ∀ᶠ w in 𝓝 x, ∀ t, p t = w → F t ∈ Ioo (0:ℝ) 1 := by
    have m : F 0 ∈ Ioo (0:ℝ) 1 := start.symm ▸ hy
    have cl : IsClosed (p '' (F ⁻¹' Ioo 0 1)ᶜ) :=
      ((isOpen_Ioo.preimage F.continuous).isClosed_compl.isCompact.image p.continuous).isClosed
    have miss : x ∉ p '' (F ⁻¹' Ioo 0 1)ᶜ := by
      rintro ⟨t,ht,e⟩; exact ht ((ip (e.trans p.source.symm)).symm ▸ m)
    filter_upwards [cl.isOpen_compl.mem_nhds miss] with w off t e
    exact by_contra fun k => off ⟨t,k,e⟩
  have small : ∀ᶠ q in 𝓝 ((0,y) : Grid), signed b (q.2-y) < f 1 := by
    have c : Continuous (fun p : Grid => signed b (p.2-y)) :=
      (sign_cont _).comp (continuous_snd.sub continuous_const)
    apply c.continuousAt.eventually (eventually_lt_nhds _)
    simpa [start] using (show signed b (F 0-y) < f 1 from mono zero_lt_one)
  refine ⟨b,?_⟩
  rw [← arc_interior p ip]
  have near : ∀ᶠ w in 𝓝 (B.line (0,y)), ∀ t, p t = w → F t ∈ Ioo (0:ℝ) 1 := by rwa [eq]
  filter_upwards [B.cont.continuousAt.eventually near,small,
    continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hy)] with q h k m
  constructor
  · rintro ⟨t,ht,r⟩
    have e := B.line_inj (h _ r) m ((act t).trans r)
    refine ⟨(congrArg Prod.fst e).symm,?_⟩
    rw [← show F t = q.2 from congrArg Prod.snd e,← zero]
    exact mono ht.1
  rintro ⟨e,d⟩
  obtain ⟨t,h⟩ := (isPreconnected_range cf).Icc_subset (mem_range_self 0) (mem_range_self 1)
    ⟨zero.trans_le d.le,k.le⟩
  have ht : 0 < t := mono.lt_iff_lt.mp (zero.trans_lt (d.trans_eq h.symm))
  have hu : t < 1 := mono.lt_iff_lt.mp (h.trans_lt k)
  refine ⟨t,⟨ht,hu⟩,(act _).symm.trans (congrArg B.line (Prod.ext e.symm ?_))⟩
  exact sub_left_injective (b := y) (signed_inj b h)

end Equator

structure Adapted (A : Seam) (S : Strings I) extends Equator A where
  free : toEquator.line 0 ∉ S.X
  straight : ∀ x ∈ S.X ∩ A.J, ∀ b, toEquator.Straight S x b
  along : A.Along S

namespace Adapted
variable (B : Adapted A S) {u : Bool × I}

theorem exists_for [Finite I] (a : A.Along S) : Nonempty (Adapted A S) := by
  obtain ⟨B,f,k⟩ := Equator.adapt A S
  exact ⟨B,f,k,a⟩

lemma coord (m : x ∈ S.X) (h : x ∈ A.J) : ∃ y ∈ Ioo (0:ℝ) 1, B.line (0,y) = x :=
  B.representative (fun e => B.free (e.symm ▸ m)) h

def arm (y : ℝ) (w p : Grid) := ∃ t : ℝ, 0 < t ∧ p = (t*w.1,y+t*w.2)

theorem linear (hy : y ∈ Ioo (0:ℝ) 1) (eq : B.line (0,y) = S.foot u) :
    ∃ w : Grid, w ≠ 0 ∧ (w.1 < 0 ↔ S.middle u.2 ⊆ A.side false) ∧
      ∀ᶠ q in 𝓝 ((0,y) : Grid), B.line q ∈ S.middle u.2 ↔ arm y w q := by
  obtain ⟨v,hv⟩ := S.middle_nonempty u.2
  rcases A.going B.along u.2 with sub|⟨b,hb⟩
  · obtain ⟨z,_,_,a,m⟩ := Strings.direct_end
      (⟨u,rfl,sdiff_subset.trans sub⟩ : S.entrants (S.foot u) A.J)
    obtain ⟨b,h⟩ := B.tangent a sub hy eq
    refine ⟨(0,signed b 1),by cases b <;> simp [signed],iff_of_false (lt_irrefl _)
      (fun h => (A.reg false).off (h hv) (sub hv.1)),?_⟩
    change S.middle u.2 = _ at m
    rw [m]
    filter_upwards [h] with q k
    rw [k]; cases b <;> simp only [arm,signed,Bool.false_eq_true,ite_false,ite_true,Prod.ext_iff,
      mul_zero,mul_neg,mul_one] <;> constructor
    · rintro ⟨e,f⟩; exact ⟨_,f,e,by linarith⟩
    · rintro ⟨t,f,e,k'⟩; exact ⟨e,by linarith⟩
    · rintro ⟨e,f⟩; exact ⟨_,f,e,by linarith⟩
    rintro ⟨t,f,e,k'⟩; exact ⟨e,by linarith⟩
  have m : S.foot u ∈ A.J := eq ▸ (B.at_wall _).mpr rfl
  obtain ⟨l,e⟩ := B.straight _ ⟨S.foot_mem u,m⟩ b _ hy eq u ⟨rfl,hb⟩
  refine ⟨(signed b 1,l),by cases b <;> simp [signed],?_,?_⟩
  · cases b
    · exact iff_of_true (by simp [signed]) hb
    exact iff_of_false (by simp [signed]) (fun k => A.opposite (hb hv) (k hv))
  filter_upwards [e] with p h
  rw [h]
  constructor
  · rintro ⟨a,d⟩
    refine ⟨_,a,Prod.ext ?_ ?_⟩ <;> cases b <;> simp [signed] at d ⊢ <;> linarith
  rintro ⟨t,ht,rfl⟩
  cases b <;> simp [signed,ht,mul_comm]

#print axioms linear

end Adapted
end Diao.Plot
end
