module

public import Diao.Outlines
public import Diao.Adjust
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
A common open gap, independent of the number, size or row breaks of the
lists. In the coordinates of the sheet the gap is a straight interval.
It detects the direction of the entire parametrized boundary circle.
-/

@[expose] public section

open Function Metric
open Set hiding center

noncomputable section
namespace Diao.Rack

variable {R S k : ℕ} {D d : ℝ} (B : Rack R k D) (P : Ledger R k)

def sample : P.Socket → ℝ → Space
  | .inl b, t => rail (signed b D) (t*D)
  | .inr j, t => rail (t*aperture R) (B.site j+aperture R)

private lemma shrink {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (-1/4)) :
    B.xs.slide (drift (100*L R)) (t*L R) = t*aperture R := by
  have l := mul_le_mul_of_nonneg_right ht.1 B.size.le
  have r := mul_le_mul_of_nonneg_right ht.2 B.size.le
  rw [Ruler.slide,drift,max_eq_left (by linarith [B.size])]
  simp only [xs,infDist_singleton,Real.dist_eq]
  rw [abs_of_nonneg (by linarith [B.size] : 0 ≤ t*L R - -L R),
    abs_of_nonpos (by linarith [B.size] : t*L R - L R ≤ 0),
    min_eq_left (by linarith [B.size] : t*L R - -L R ≤ L R),
    min_eq_right (by linarith [B.size] : L R ≤ -(t*L R-L R)),aperture]
  field_simp [B.size.ne']; ring

private lemma tuck_edge (a : P.Socket) {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (-1/4)) :
    let W := B.mouth P a
    B.tuck (B.edge P a (t*W.S,W.S)) = B.sample P a t := by
  cases a with
  | inl b =>
    change B.tuck (inlet D (signed b D) (t*D,D)) = _
    rw [B.fixed (show D-D ≤ 0 from sub_nonpos.mpr le_rfl)]
    ext i; fin_cases i; exacts [rfl,rfl,sub_self D]
  | inr j =>
    change B.tuck (outlet (B.site j) (100*L R) (t*L R,L R)) = _
    ext i; fin_cases i
    · exact B.shrink ht
    · change B.ys.half.slide (drift (100*L R)) (B.site j+L R) = B.site j+aperture R
      rw [B.ys.half.add (.inr ⟨j,rfl⟩),drift,max_eq_left (by linarith [B.size]),aperture]; ring
    exact min_eq_right (by change 0 ≤ 100*L R; linarith [B.size])

theorem samples (a : P.Socket) : ∃ f : ℝ → ℝ, StrictMono f ∧
    f (-1/4) < f (-1/2) + Belt.period (P.count a) ∧
    ∀ t ∈ Icc (-1/2:ℝ) (-1/4), (B.slate P (B.ringAt P a (f t))).val = B.sample P a t := by
  let W := B.mouth P a
  obtain ⟨u,eq⟩ := B.perimeter_dial P a
  obtain ⟨F,start,lap⟩ := u.line
  let f (t : ℝ) := F.symm (W.S+t*W.S)
  have hs := W.face.pos
  refine ⟨f,fun _ _ lt => F.symm.strictMono (add_lt_add_right (mul_lt_mul_of_pos_right lt hs) _),?_,?_⟩
  · apply F.strictMono.lt_iff_lt.mp
    rw [lap]; simp only [f,OrderIso.apply_symm_apply]; unfold W at *; linarith
  intro t ht
  let x := f t
  have e : F x = W.S+t*W.S := F.apply_symm_apply _
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico (Belt.pos (P.count a)) x 0
  rw [zero_add,zsmul_eq_mul] at hi
  let y := x-i*Belt.period (P.count a)
  have id : (x : Label (P.count a)) = y := by simp [y,← zsmul_eq_mul,AddCircle.coe_period]
  have repr : F x = u.f y + i*(8*W.S) := by
    rw [← start y hi,← AddCircle.lift_add_int_mul lap]; unfold y; rw [sub_add_cancel]
  change (B.slate P (B.hinge P a x center).val).val = _
  rw [id,eq _ hi,← Square.period hs (u.f y) 0 i,← repr,e]
  have m : W.S+t*W.S ∈ Icc (W.S/2) (3*W.S/2) := by
    constructor <;> nlinarith [ht.1,ht.2]
  rw [Square.straight hs m (by rw [abs_zero]; linarith),add_sub_cancel_left,add_zero]
  exact B.tuck_edge P a ht

namespace Respace

variable {B} {C : Rack S k d} (e : B.Respace C) (cap : ∀ b j, P.sizes b j ≤ S*S)

theorem aligned_samples (a : P.Socket) {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (-1/4)) :
    e.grow (B.sample P a t) = C.sample (P.regrid cap) a t := by
  cases a with
  | inl b =>
    have big : D/4 ≤ |t*D| := by nlinarith [ht.2,B.endFace.pos,neg_le_abs (t*D)]
    ext i; fin_cases i
    · exact (e.end_eq b _).mpr rfl
    · change e.y (t*D) = t*d
      rw [e.fixed _ (B.outside _ big)]; nlinarith [congrArg (t*·) e.wide]
    exact mul_zero _
  | inr j =>
    have a : 0 < aperture R := by unfold aperture; linarith [B.size]
    ext i; fin_cases i
    · change e.a*(t*aperture R) = t*aperture S
      rw [e.scales]; ring
    · change e.y (B.site j+aperture R) = C.site j+aperture S
      rw [e.fixed _ (B.fringe j _ (by simp [abs_of_pos a])),e.scales,e.aligned,mul_add]
    exact mul_zero _

theorem orientation (a : P.Socket) : Likewise (e.skins P cap ∘ B.ringAt P a)
    (C.ringAt (P.regrid cap) a) := by
  obtain ⟨f,fm,hf,sf⟩ := B.samples P a
  obtain ⟨g,gm,hg,sg⟩ := C.samples (P.regrid cap) a
  have same (t : ℝ) (ht : t ∈ Icc (-1/2:ℝ) (-1/4)) :
      e.skins P cap (B.ringAt P a (f t)) = C.ringAt (P.regrid cap) a (g t) := by
    apply (C.slate _).injective
    apply Subtype.ext
    erw [e.square,sf t ht,sg t ht,e.aligned_samples P cap a ht]
  have l : (-1/2:ℝ) < -3/8 := by norm_num
  have r : (-3/8:ℝ) < -1/4 := by norm_num
  exact ⟨_,_,_,_,_,_,fm l,fm r,hf,gm l,gm r,hg,same _ ⟨le_rfl,(l.trans r).le⟩,
    same _ ⟨l.le,r.le⟩,same _ ⟨(l.trans r).le,le_rfl⟩⟩

#print axioms samples
#print axioms orientation

end Respace
end Diao.Rack
end
