module

public import Diao.Expand

/-!
An embedded bilateral shell over the punctured roof and the return
rectangle. Level zero contains the required tracks. Topological depth
is shared across attaching sections; it is not the normal tube radius.
-/

@[expose] public section

open Set Function Metric Topology

noncomputable section
namespace Diao.Rack

variable {R k : ℕ} {D : ℝ} (B : Rack R k D) (P : Ledger R k)

private theorem closed : IsClosed (B.skin P 0) := by
  have foot (j : Fin k) : Continuous (B.footDist j) := by unfold footDist; fun_prop
  have deck : B.plate P 0 = {p : Space | |p 0| ≤ D ∧ floorDist D p = D ∧
      (p 2 ≤ -D ∨ ∀ j, P.split j = true → L R ≤ B.footDist j p)} := by
    simp only [plate,add_zero]
    ext p
    constructor
    · rintro ⟨a,b,h⟩
      refine ⟨a,b,or_iff_not_imp_left.mpr ?_⟩
      intro low j hj
      by_contra lt
      have small := B.deck (p := p) (j := j) (by linarith [B.size])
      rw [floorDist,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ p 2+D)] at b
      have z := (max_eq_iff.mp b).resolve_left (fun e => by linarith [e.1,B.endFace.pos])
      exact lt (h (by linarith [z.1]) _ hj)
    rintro ⟨a,b,h⟩
    exact ⟨a,b,fun e => h.resolve_left (by linarith [B.endFace.pos])⟩
  rw [skin,deck]
  apply IsClosed.union
  · rw [ofPred_and,ofPred_and,ofPred_or,ofPred_forall]
    refine (isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_eq (by unfold floorDist; fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).union (isClosed_iInter ?_)))
    intro j
    by_cases h : P.split j = true
    · simp only [h,true_implies]; exact isClosed_le continuous_const (foot j)
    simp [h]
  rw [wall,ofPred_and,ofPred_and,ofPred_exists]
  refine (isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_iUnion_of_finite ?_))
  intro j
  rw [ofPred_and]
  exact isClosed_const.inter (isClosed_eq (foot j) continuous_const)

abbrev Depth := Icc (-1:ℝ) 1

include B in
lemma thin (u : Depth) : |(u:ℝ)| ≤ L R/32 := by
  linarith only [B.scale.1,show |(u:ℝ)| ≤ 1 from abs_le.mpr u.property]

def center : Depth := ⟨0,by norm_num⟩

theorem compact : IsCompact (B.skin P 0) := by
  apply B.homeomorph.isEmbedding.isCompact_iff.mpr
  refine (isCompact_closedBall 0 (6*D)).of_isClosed_subset
    (B.homeomorph.isClosedMap _ (B.closed P)) ?_
  intro p hp
  have hd := B.endFace.pos
  obtain ⟨a,b,c,d⟩ := B.box P (B.thin center) hp
  have bound : |p 2| ≤ 3*D := abs_le.mpr ⟨c,by linarith [B.size,B.room]⟩
  rw [mem_closedBall_zero_iff]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 6*D)).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  linarith only [(sq_le_sq₀ (abs_nonneg _) hd.le).mpr a,
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr b,
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr bound,sq_nonneg D]

def shell (p : B.skin P 0 × Depth) := B.warp (B.expand p.2 p.1)

theorem bilateral : IsClosedEmbedding (B.shell P) := by
  let _ : CompactSpace (B.skin P 0) := isCompact_iff_compactSpace.mp (B.compact P)
  have c : Continuous (B.shell P) := B.continuous_warp.comp (B.continuous_expand.comp
    (continuous_snd.subtypeVal.prodMk continuous_fst.subtypeVal))
  apply c.isClosedEmbedding
  rintro ⟨⟨x,hx⟩,s⟩ ⟨⟨y,hy⟩,t⟩ e
  have eq : B.expand s x = B.expand t y := B.homeomorph.injective e
  obtain rfl : s = t := Subtype.ext (B.levels P (B.thin s) (B.thin t)
    ((B.expand_skin P (B.thin s) x).mpr hx) (eq.symm ▸ (B.expand_skin P (B.thin t) y).mpr hy))
  obtain rfl := (B.expand_bij (B.thin s)).1 eq
  rfl

theorem shell_image (u : Depth) : range (fun p => B.shell P (p,u)) = B.relief P u := by
  rw [← B.relief_eq P (B.thin u),image_eq_range]; rfl

def laid := {p : B.skin P 0 × Depth | (p.1:Space) ∈ B.skeleton P ∧ p.2 = center}

theorem laid_image : B.shell P '' B.laid P = B.warp '' B.skeleton P := by
  have eq (p : B.skin P 0) : B.shell P (p,center) = B.warp p := congrArg B.warp (B.expand_zero p)
  ext q
  constructor
  · rintro ⟨⟨p,u⟩,⟨h,e⟩,rfl⟩
    change u = center at e
    exact ⟨p,h,by rw [e,eq]⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨(⟨p,B.carries P hp⟩,center),⟨hp,rfl⟩,eq _⟩

theorem shell_pipes : Pipes (B.shell P '' B.laid P) := by rw [B.laid_image]; exact B.pipes _

#print axioms bilateral
#print axioms shell_image
#print axioms shell_pipes

end Diao.Rack
end
