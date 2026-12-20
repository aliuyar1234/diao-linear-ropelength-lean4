module

public import Diao.Stamp

/-!
Remove a change of face coordinates from a standard window. The result
is a homeomorphism of the abstract parametric annulus, not just a
permutation of the marks. Each signed level is kept fixed. The comb
can have unused teeth, and even the empty window has the full annulus.
-/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao.Stamp

open Rack

variable {R n : ℕ} {s : ℝ} (d : Roll) (b : Bool) (start : Fin (n+1))

def decorate (R : ℕ) (p : Point) :=
  (p.1,p.2 + if 0 ≤ p.2 then Slot.comb R p.1 else 0)

lemma sharp (hr : 0 < R) (u : Depth) : |(u:ℝ)| ≤ L R/8 := by
  have a : (1:ℝ) ≤ R := by exact_mod_cast hr
  unfold L; rw [abs_le]; constructor <;> linarith [u.property.1,u.property.2]

private lemma coords (hr : 0 < R) {x : ℝ} (h : |x| ≤ 100*R) :
    origin R d + x ∈ Ico 0 (8*L R) := by
  have p : 0 < L R := by unfold L; positivity
  have w : |x| ≤ L R/2 := by unfold L; linarith [Nat.cast_nonneg (α := ℝ) R]
  have m : (d.index.val:ℝ) ≤ 3 := by exact_mod_cast (show d.index.val ≤ 3 by omega)
  unfold origin
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d.index.val) (by positivity : 0 ≤ 2*L R),
      neg_le_abs x]
  linarith [mul_le_mul_of_nonneg_right m (show 0 ≤ 2*L R by positivity),le_abs_self x]

lemma graphic (hr : 0 < R) (u : Depth) (hs : s ∈ Ico 0 (8*L R)) :
    d.rev.flat (Square.place (L R) s (Slot.comb R (s-origin R d)+u)) =
      decorate R (d.rev.flat (Square.place (L R) s u)) := by
  have big : (1:ℝ) ≤ R := by exact_mod_cast hr
  have p : 0 < L R := by unfold L; positivity
  have a := sharp hr u
  have h : 0 ≤ L R+u := by linarith [neg_le_abs (u:ℝ)]
  by_cases hit : |s-origin R d| ≤ 100*R
  · have k : |Slot.comb R (s-origin R d)+u| ≤ L R/8 := by
      obtain ⟨l,r⟩ := Slot.range hr (s-origin R d)
      unfold L; rw [abs_le]; constructor <;> linarith [u.property.1,u.property.2]
    have t := offset hr d hit k
    have o := offset hr d hit a
    rw [add_sub_cancel] at t o
    rw [t,o,d.rev_flat,d.rev_flat,decorate,ite_eq_left h]
    exact Prod.ext rfl (by dsimp; ring)
  rw [Slot.off (le_of_not_ge hit),zero_add]
  let q := d.rev.flat (Square.place (L R) s u)
  change q = decorate R q
  have clear : 0 ≤ q.2 → 100*R ≤ |q.1| := by
    intro hi
    by_contra! short
    have radius : ‖q‖ = L R+u := by
      rw [show q = d.rev.flat _ from rfl,d.rev.flat_norm,Square.radius p (by linarith)]
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hi] at radius
    have ht : q.2 = L R+u := (max_eq_iff.mp radius).resolve_left (by
      intro e; unfold L at e; linarith [e.1,u.property.1]) |>.1
    have e := offset hr d short.le a
    rw [← ht,Prod.mk.eta,d.flat_rev] at e
    have k := Square.unique p (by linarith : |(u:ℝ)| ≤ L R/4) (coords d hr short.le) hs e
    exact hit (by rw [← k,add_sub_cancel_left]; exact short.le)
  unfold decorate
  split
  next pos => rw [Slot.off (clear pos),add_zero]
  rw [add_zero]

lemma flip_decorate (R : ℕ) (p : Point) :
    flipX b (decorate R p) = decorate R (flipX b p) := by
  cases b <;> simp [flipX,signed,decorate,Slot.even]

def normal (x : Label n × Depth) := flipX b (d.rev.flat ((face n d b start).patch.map x))

theorem normal_mark (i : Fin n) : normal d b start (label i,center) = point (order b start i) := by
  rw [normal,mark,d.rev_flat,flipX_twice]

theorem normal_layer (u : Depth) : range (fun x => normal d b start (x,u)) =
    decorate (dim n) '' {p | ‖p‖ = L (dim n) + u} := by
  let R := dim n
  have p : 0 < L R := by have := pos n; unfold R L; positivity
  have k : |(u:ℝ)| ≤ L R/4 := by linarith [show |(u:ℝ)| ≤ L R/8 from sharp (pos n) u]
  rw [show (fun x => normal d b start (x,u)) = (flipX b ∘ d.rev.flat) ∘
    (fun x => (face n d b start).patch.map (x,u)) from rfl,range_comp,Window.patch_at]
  have e (s) : (face n d b start).face.relief s = Slot.comb R (s-origin R d) := by
    simp [face,Window.standard,Window.single,Bank.relief,origin,R]
  rw [Face.sectionAt,image_image]
  simp only [e,comp_apply]
  change (fun s => flipX b (d.rev.flat (Square.place (L R) s
    (Slot.comb R (s-origin R d) + u)))) '' Ico 0 (8*L R) = _
  have f (q : Point) : ‖flipX b q‖ = ‖q‖ := by simp [flipX,Prod.norm_def,abs_signed]
  ext q : 1; constructor
  · rintro ⟨s,hs,rfl⟩
    dsimp only
    rw [graphic d (show 0 < R from pos n) u hs,flip_decorate]
    refine ⟨_,?_,rfl⟩
    rw [mem_ofPred,f,d.rev.flat_norm,Square.radius p k]
  rintro ⟨y,hy,rfl⟩
  obtain ⟨s,hs,eq⟩ := (Square.frame p k (d.flat (flipX b y))).mp (by rw [d.flat_norm,f]; exact hy)
  refine ⟨s,hs,?_⟩
  dsimp only
  rw [graphic d (show 0 < R from pos n) u hs,flip_decorate,eq,d.rev_flat,flipX_twice]

theorem normal_embedded : IsClosedEmbedding (normal d b start) := by
  let _ : Fact (0 < Belt.period n) := ⟨Belt.pos n⟩
  have h : Continuous (flipX b) := by unfold flipX signed; split <;> fun_prop
  exact (h.comp (d.rev.continuous_flat.comp (face n d b start).patch.map.continuous)).isClosedEmbedding
    ((LeftInverse.injective (flipX_twice b)).comp (d.rev.flat_inj.comp (face n d b start).patch.inj))

private lemma reparam : ∃ α : Label n × Depth ≃ₜ Label n × Depth,
    (∀ z, (plain n).patch.map (α z) = normal d b start z) ∧ (∀ z, (α z).2 = z.2) := by
  let f := (plain n).patch
  have e (u) : range (fun x => normal d b start (x,u)) = range (fun x => f.map (x,u)) :=
    (normal_layer d b start u).trans (normal_layer ⟨false,true⟩ true (n := n) 0 u).symm
  have h : range (normal d b start) = range f.map := by
    ext x; constructor
    · rintro ⟨⟨p,u⟩,rfl⟩
      obtain ⟨q,hq⟩ := (e u).subset (mem_range_self p)
      exact ⟨(q,u),hq⟩
    rintro ⟨⟨p,u⟩,rfl⟩
    obtain ⟨q,hq⟩ := (e u).symm.subset (mem_range_self p)
    exact ⟨(q,u),hq⟩
  let _ : Fact (0 < Belt.period n) := ⟨Belt.pos n⟩
  let g := (normal_embedded d b start).isEmbedding.toHomeomorph
  let k := (f.map.continuous.isClosedEmbedding f.inj).isEmbedding.toHomeomorph
  let α := (g.trans (Homeomorph.setCongr h)).trans k.symm
  have eq (z) : f.map (α z) = normal d b start z := congrArg Subtype.val
    (k.apply_symm_apply (Homeomorph.setCongr h (g z)))
  refine ⟨α,eq,?_⟩
  rintro ⟨x,u⟩
  obtain ⟨y,ey⟩ := (e u).subset (mem_range_self x)
  have hy : α (x,u) = (y,u) := f.inj ((eq (x,u)).trans ey.symm)
  rw [hy]

theorem relabel : ∃ α : Label n × Depth ≃ₜ Label n × Depth,
    (∀ z, (plain n).patch.map (α z) = normal d b start z) ∧ (∀ z, (α z).2 = z.2) ∧
    ∀ i, α (label i,center) = (label (order b start i),center) := by
  obtain ⟨α,eq,h⟩ := reparam d b start
  refine ⟨α,eq,h,fun i => (plain n).patch.inj ?_⟩
  rw [eq,plain_mark,normal_mark]

def rename := (relabel d b start).choose

theorem depth (z) : (rename d b start z).2 = z.2 := (relabel d b start).choose_spec.2.1 z

theorem names (i) : rename d b start (label i,center) = (label (order b start i),center) :=
  (relabel d b start).choose_spec.2.2 i

theorem apply_rename (z) : (face n d b start).patch.map z =
    d.flat (flipX b ((plain n).patch.map (rename d b start z))) := by
  rw [rename,(relabel d b start).choose_spec.1 z,normal,flipX_twice,d.flat_rev]

end Diao.Stamp

#print axioms Diao.Stamp.normal_layer
#print axioms Diao.Stamp.relabel

end
