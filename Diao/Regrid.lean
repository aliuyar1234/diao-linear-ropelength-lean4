module

public import Diao.Respace

/-!
Change the grid size on an entire cylinder. The same coordinate change
matches both lists at each of the square holes, not just their union.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao

variable {R S k : ℕ} {D d : ℝ} {B : Rack R k D} {C : Rack S k d}

def Ledger.regrid (P : Ledger R k) (cap : ∀ b j, P.sizes b j ≤ S*S) : Ledger S k :=
  ⟨P.split,P.left,P.right,P.matchOrd,cap false,cap true⟩

namespace Rack.Respace

variable (e : B.Respace C)

def grow (p : Space) : Space := !₂[e.a*p 0,e.y (p 1),e.a*p 2]

@[fun_prop] lemma cont : Continuous e.grow := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.mul (PiLp.continuous_apply 2 _ 0)
  · exact e.y.continuous.comp (PiLp.continuous_apply 2 _ 1)
  exact continuous_const.mul (PiLp.continuous_apply 2 _ 2)

lemma bij : Bijective e.grow := by
  constructor
  · intro p q h
    ext i; fin_cases i
    · exact mul_left_cancel₀ e.pos.ne' (congrArg (· 0) h)
    · exact e.y.injective (congrArg (· 1) h)
    exact mul_left_cancel₀ e.pos.ne' (congrArg (· 2) h)
  intro p
  refine ⟨!₂[p 0/e.a,e.y.symm (p 1),p 2/e.a],?_⟩
  ext i; fin_cases i
  exacts [mul_div_cancel₀ _ e.pos.ne',e.y.apply_symm_apply _,mul_div_cancel₀ _ e.pos.ne']

lemma scales : aperture S = e.a * aperture R := by rw [aperture,aperture,e.ratio]; ring

lemma zero (p) : e.grow p 2 = 0 ↔ p 2 = 0 := mul_eq_zero.trans (or_iff_right e.pos.ne')

lemma end_eq (b : Bool) (p) : e.grow p 0 = signed b d ↔ p 0 = signed b D := by
  have h : signed b d = e.a * signed b D := by cases b <;> simp [signed,e.wide]
  rw [h]; exact mul_right_inj' e.pos.ne'

private lemma level {c r : ℝ} (left : e.y (c-r) = e.a * (c-r)) (right : e.y (c+r) = e.a*(c+r))
    (x) : (|e.y x - e.a*c| ≤ e.a*r ↔ |x-c| ≤ r) ∧ (e.a*r ≤ |e.y x - e.a*c| ↔ r ≤ |x-c|) := by
  have h := ticks_iff (c := c) (r := r) (s := e.a*r) (f := fun t => e.y t - e.a*c + c)
    (fun _ _ lt => add_lt_add_left (sub_lt_sub_right (e.y.strictMono lt) _) _)
    (by rw [left]; ring) (by rw [right]; ring) x
  rwa [add_sub_cancel_right] at h

lemma barrel_iff (p) : e.grow p ∈ barrel d ↔ p ∈ barrel D := by
  have test (x) (hx : |x| = D) := e.fixed x (B.outside x (by linarith [B.endFace.pos]))
  have y := e.level (c := 0) (r := D) (test _ (by simp [abs_of_pos B.endFace.pos]))
    (test _ (by simp [abs_of_pos B.endFace.pos])) (p 1)
  simp only [mul_zero,sub_zero] at y
  change |e.a*p 0| ≤ d ∧ ‖(e.y (p 1),e.a*p 2 + d)‖ = d ↔ _
  simp only [e.wide,← mul_add,barrel,mem_ofPred_eq,floorDist]
  simp only [le_antisymm_iff,Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_of_pos e.pos,
    max_le_iff,le_max_iff,y.1,y.2,mul_le_mul_iff_right₀ e.pos]

lemma hole_iff (p : Space) (j) :
    (C.footDist j (e.grow p) ≤ aperture S ↔ B.footDist j p ≤ aperture R) ∧
    (aperture S ≤ C.footDist j (e.grow p) ↔ aperture R ≤ B.footDist j p) := by
  have a : 0 < aperture R := by unfold aperture; linarith [B.size]
  have y := e.level (c := B.site j) (r := aperture R)
    (e.fixed _ (B.fringe j _ (by simp [abs_of_pos a])))
    (e.fixed _ (B.fringe j _ (by simp [abs_of_pos a]))) (p 1)
  simp only [footDist,Prod.norm_def,Real.norm_eq_abs,max_le_iff,le_max_iff,e.aligned,e.scales,
    show e.grow p 0 = e.a*p 0 from rfl,show e.grow p 1 = e.y (p 1) from rfl,
    abs_mul,abs_of_pos e.pos,mul_le_mul_iff_right₀ e.pos,y.1,y.2,and_self]

variable (P : Ledger R k) (cap : ∀ b j, P.sizes b j ≤ S*S)

theorem field_iff (p) : e.grow p ∈ C.field (P.regrid cap) ↔ p ∈ B.field P := by
  simp only [field,mem_ofPred_eq,e.barrel_iff,e.zero,Ledger.regrid,fun j => (e.hole_iff p j).2]

theorem strokes_iff (p) : e.grow p ∈ C.strokes (P.regrid cap) ↔ p ∈ B.strokes P := by
  rw [strokes,strokes,mem_ofPred_eq,mem_ofPred_eq,e.zero]
  refine and_congr_right fun _ => exists_congr fun j => exists_congr fun b =>
    and_congr (exists_congr fun i => ?_) (imp_congr_right fun _ => ?_)
  · exact (e.tracks j i (i.isLt.trans_le (P.cap b j)) (i.isLt.trans_le (cap b j))) ▸
      e.y.injective.eq_iff
  change 0 ≤ signed b (e.a*p 0) ↔ 0 ≤ signed b (p 0)
  rw [show signed b (e.a*p 0) = e.a*signed b (p 0) by cases b <;> simp [signed],
    mul_nonneg_iff_of_pos_left e.pos]

def fields : B.field P ≃ₜ C.field (P.regrid cap) := by
  have bij : BijOn e.grow (B.field P) (C.field (P.regrid cap)) := by
    refine ⟨fun _ hp => (e.field_iff P cap _).mpr hp,e.bij.1.injOn,?_⟩
    intro y hy
    obtain ⟨x,rfl⟩ := e.bij.2 y
    exact ⟨x,(e.field_iff P cap _).mp hy,rfl⟩
  let _ : CompactSpace (B.skin P 0) := isCompact_iff_compactSpace.mp (B.compact P)
  let _ : CompactSpace (B.field P) := (B.slate P).compactSpace
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bij.bijective)
    ((e.cont.comp continuous_subtypeVal).subtype_mk _)

def skins : B.skin P 0 ≃ₜ C.skin (P.regrid cap) 0 :=
  ((B.slate P).trans (e.fields P cap)).trans (C.slate _).symm

lemma square (x) : (C.slate _ (e.skins P cap x)).val = e.grow (B.slate P x).val :=
  congrArg Subtype.val ((C.slate _).apply_symm_apply (e.fields P cap (B.slate P x)))

theorem path (x) : (e.skins P cap x).val ∈ C.skeleton (P.regrid cap) ↔ x.val ∈ B.skeleton P := by
  rw [← slate_path,← B.slate_path,e.square,e.strokes_iff]

#print axioms square
#print axioms path

end Rack.Respace
end Diao
end
