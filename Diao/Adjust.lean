module

public import Diao.Three

/-!
An isotopy of the boundary circles relative to the marks is enough to
correct any parametrization of a diagram drawn on the board. Use only
the middle level of the already constructed two-sided motion.
-/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao.Score

open Rack

variable {h : Gate → ℕ} {R : ℕ} (s : Score h R)

theorem point_emb (i) : IsEmbedding (s.point i) := by
  let _ : Fact (0 < Belt.period (s.count i)) := ⟨Belt.pos _⟩
  let _ : CompactSpace (Label (s.count i)) := by unfold Label; infer_instance
  suffices h : Continuous (s.point i) ∧ Injective (s.point i) from (h.1.isClosedEmbedding h.2).isEmbedding
  rcases i with a|⟨l,b⟩
  · let j (x : Label (s.P.count a)) := (s.plate.hinge s.P a x center).val
    have cont : Continuous j := continuous_subtypeVal.comp
      ((s.plate.hinge_continuous s.P a).comp (continuous_id.prodMk continuous_const))
    have inj : Injective j := by
      intro x y eq
      have e := congrArg (fun z => (s.plate.reference s.P).read a z center)
        (show s.plate.hinge s.P a x center = s.plate.hinge s.P a y center from Subtype.ext eq)
      simpa only [hinge_read] using e
    exact ⟨continuous_inl.comp cont,Sum.inl_injective.comp inj⟩
  have co : Continuous (s.point (.inr (l,b))) := continuous_inr.comp
    (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))
  refine ⟨co,fun _ _ e => ?_⟩
  exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2)).1

theorem Tune.middle {s : Score h R} (w : s.Tune) :
    ∃ d : s.Board → s.Board, Continuous d ∧ Bijective d ∧ (∀ v, d v ∈ s.path ↔ v ∈ s.path) ∧
      ∀ i x, d (s.point i x) = s.point i (w.slide i (1,x)) := by
  obtain ⟨e,path,rim⟩ := s.unroll
  let f (x : s.Paper) := (w.deform.turn (x,center)).1
  have fc : Continuous f := (w.deform.turn.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have bij : Bijective f := by
    refine ⟨fun _ _ eq => (Prod.mk.inj (w.deform.bijective.1 (Prod.ext eq rfl))).1,?_⟩
    intro y
    obtain ⟨⟨x,u⟩,eq⟩ := w.deform.bijective.2 (y,center)
    obtain rfl : u = center := (Prod.mk.inj eq).2
    exact ⟨x,(Prod.mk.inj eq).1⟩
  have ink (x) : f x ∈ s.lines ↔ x ∈ s.lines := by
    have a := Set.ext_iff.mp w.deform.ink (x,center)
    change (f x,center) ∈ midset s.lines ↔ (x,center) ∈ midset s.lines at a
    simpa only [in_midset,and_true] using a
  have border (i x) : f (s.border i x) = s.border i (w.slide i (1,x)) :=
    congrArg Prod.fst (w.end_eq i x center)
  refine ⟨e ∘ f ∘ e.symm,e.continuous.comp (fc.comp e.symm.continuous),
    e.bijective.comp (bij.comp e.symm.bijective),?_,?_⟩
  · intro x
    simpa only [comp_apply,e.apply_symm_apply] using ((path _).trans
      ((ink (e.symm x)).trans (path _).symm))
  intro i x
  rw [comp_apply,comp_apply,← rim,e.symm_apply_apply,border,rim]

theorem adjust {X : Type} [TopologicalSpace X] {E : s.Board → X} (emb : IsEmbedding E)
    {f : ∀ i, Label (s.count i) → X} (ef : ∀ i, IsEmbedding (f i))
    (hit : ∀ i, range (f i) = range (E ∘ s.point i))
    (sense : ∀ i, Likewise (f i) (E ∘ s.point i))
    (fixed : ∀ i j, f i (label j) = E (s.point i (label j))) :
    ∃ d : s.Board → s.Board, Continuous d ∧ Bijective d ∧ (∀ v, d v ∈ s.path ↔ v ∈ s.path) ∧
      ∀ i x, E (d (s.point i x)) = f i x := by
  choose m bij zero marks acts using fun i =>
    (sense i).motion (ef i) (emb.comp (s.point_emb i)) (hit i) (fixed i)
  let w : s.Tune := ⟨m,bij,zero,marks⟩
  obtain ⟨d,c,b,h,e⟩ := w.middle
  refine ⟨d,c,b,h,fun i x => ?_⟩
  rw [e]; exact acts i x

#print axioms adjust

end Diao.Score
end
