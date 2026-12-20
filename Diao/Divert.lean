module

public import Diao.Latitude

/-! Simultaneously keep all old side assignments and realize the
ordinary toll exactly. The pole set can include isolated vertices. -/

@[expose] public section

open Set Function Topology Filter

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)
open Relief

variable {A : Seam} {I : Type} {S : Strings I} {W : Set Sphere} {B : Adapted A S}

theorem Relief.holds (H : Relief B W) : ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∃ (T : Seam) (E : Equator T), E.line = H.line d ∧
      (∀ x ∈ S.X, ∀ b, x ∈ A.side b → x ∈ T.side b) ∧
      (∀ x ∈ S.X ∩ A.J, x ∉ W → x ∈ T.side true) ∧
      ∀ x ∈ S.X ∩ A.J, x ∈ W → ∃ y ∈ Ioo (0:ℝ) 1, E.line (0,y) = x := by
  have near : ∀ᶠ d in 𝓝 (0:ℝ), ∀ p ∈ B.f ⁻¹' S.X, ∀ b, B.f p ∈ A.side b →
      0 < signed b (p.1 + d*H.h p.2) := by
    refine (eventually_all_finite (S.fin.preimage B.emb.injective.injOn)).mpr fun p _ => ?_
    refine eventually_all.mpr fun b => ?_
    by_cases v : B.f p ∈ A.side b
    · have c : Continuous (fun d => signed b (p.1 + d*H.h p.2)) :=
        (Equator.sign_cont _).comp (continuous_const.add (continuous_id.mul continuous_const))
      have e : ∀ᶠ d in 𝓝 (0:ℝ), 0 < signed b (p.1 + d*H.h p.2) :=
        c.continuousAt.eventually (eventually_gt_nhds (by simpa using (B.side p b).mp v))
      exact e.mono fun _ h _ => h
    exact Eventually.of_forall fun _ m => (v m).elim
  filter_upwards [eventually_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds near] with d hd l
  obtain ⟨T,E,e,r,old⟩ := Equator.move H d
  have eq : E.line = H.line d := by rw [H.line_eq,← e]; rfl
  refine ⟨T,E,eq,?_,?_,?_⟩
  · intro x m b k
    by_cases ran : x ∈ range B.f
    · obtain ⟨p,rfl⟩ := ran
      exact (r p b).mpr (l p m b k)
    exact old x ran b k
  · intro x m k
    obtain ⟨a,rfl⟩ := B.wall.symm.subset m.2
    have pos := (H.nonneg a).lt_of_ne (fun h => k ((H.zero a).mp h.symm))
    exact (r _ _).mpr (by simpa [signed] using mul_pos (show 0 < d from hd) pos)
  intro x m k
  obtain ⟨y,hy,j⟩ := B.coord m.1 m.2
  exact ⟨y,hy,by rw [eq,Relief.line,comp_apply,H.at_pole _ (j.symm ▸ k),j]⟩

structure Divert (A : Seam) (S : Strings I) (W : Set Sphere) where
  T : Seam
  E : Equator T
  old : ∀ x ∈ S.X, ∀ b, x ∈ A.side b → x ∈ T.side b
  keep : ∀ x ∈ S.X ∩ A.J, x ∉ W → x ∈ T.side true
  split : ∀ x ∈ S.X ∩ A.J, x ∈ W → ∃ y ∈ Ioo (0:ℝ) 1, E.line (0,y) = x
  rise : Fin (Entries A S W).ncard ↪ ℝ
  hit : ∀ i, rise i ∈ Ioo (0:ℝ) 1 ∧ E.line (0,rise i) ∉ S.X ∧ Transverse E.line S.trace (rise i)
  full : ∀ y ∈ Icc (0:ℝ) 1, E.line (0,y) ∉ W → E.line (0,y) ∈ S.trace → y ∈ range rise
  arms : ∀ u, S.foot u ∈ A.J ∩ W → ∃ y ∈ Ioo (0:ℝ) 1, E.line (0,y) = S.foot u ∧
    ∃ b, (S.middle u.2 ⊆ A.side false ↔ b = false) ∧ EndGerm E.line (S.middle u.2) y b

namespace Divert

theorem exists_for [Finite I] (along : A.Along S) (fin : W.Finite) : Nonempty (Divert A S W) := by
  obtain ⟨B⟩ := Adapted.exists_for along
  obtain ⟨H⟩ := Relief.exists_for B fin
  obtain ⟨_,⟨T,E,eq,o,k,s⟩,⟨f,i,h,a⟩,r⟩ := (H.holds.and (H.ordinary.and H.poles)).exists
  rw [← eq] at h a r
  let u : Fin (Entries A S W).ncard ≃ Entries A S W :=
    (Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)).symm
  exact ⟨T,E,o,k,s,⟨f ∘ u,i.comp u.injective⟩,fun j => h _,
    fun _ m n p => (u.surjective.range_comp f).symm.subset (a _ m n p),r⟩

variable (V : Divert A S W) {x : Sphere}

lemma pole (m : x ∈ S.X) (n : x ∈ W) : x ∈ V.T.J ↔ x ∈ A.J := by
  constructor
  · intro h
    by_contra off
    have f (b) (u : x ∈ A.side b) := (V.T.reg b).off (V.old x m b u) h
    exact (A.all off).elim (f _) (f _)
  intro h
  obtain ⟨y,_,e⟩ := V.split x ⟨m,h⟩ n
  exact e ▸ (V.E.at_wall _).mpr rfl

lemma fixed_side (m : x ∈ S.X) (n : x ∈ W) (b) : x ∈ V.T.side b ↔ x ∈ A.side b := by
  refine ⟨fun h => ?_,V.old _ m b⟩
  have no := V.T.opposite h
  have u := A.all (mt (V.pole m n).mpr ((V.T.reg _).off h))
  cases b
  · exact u.resolve_right (fun k => no (V.old _ m _ k))
  exact u.resolve_left (fun k => no (V.old _ m _ k))

lemma ordinary (m : x ∈ S.X) (n : x ∉ W) (b) :
    x ∈ V.T.side b ↔ (x ∈ A.side false ↔ b = false) := by
  rcases em (x ∈ A.side false) with u|u
  · cases b
    · exact iff_of_true (V.old _ m _ u) (iff_of_true u rfl)
    exact iff_of_false (V.T.opposite (V.old _ m _ u)) (fun h => Bool.false_ne_true (h.mp u).symm)
  have k : x ∈ V.T.side true := by
    by_cases h : x ∈ A.J
    · exact V.keep _ ⟨m,h⟩ n
    exact V.old _ m _ ((A.all h).resolve_left u)
  cases b
  · exact iff_of_false (V.T.opposite k) (fun h => u (h.mpr rfl))
  exact iff_of_true k (iff_of_false u Bool.false_ne_true.symm)

#print axioms exists_for
#print axioms ordinary

end Divert
end Diao.Plot
end
