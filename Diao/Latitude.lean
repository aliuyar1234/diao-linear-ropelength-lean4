module

public import Diao.Deflect

/-! Give a cylindrical chart its global sides. A bounded change of the
zero section cannot change the side of any point omitted by the chart. -/

@[expose] public section

open Set Function Topology Filter TauCeti Module

noncomputable section
namespace Diao.Plot.Equator
open Surgery (Sphere)

theorem of_embedding {f : Cylinder → Sphere} (h : IsOpenEmbedding f) :
    ∃ (A : Seam) (B : Equator A), B.f = f := by
  let J := range fun y => f (0,y)
  have c : Continuous (fun y => f (0,y)) := h.continuous.comp (continuous_const.prodMk continuous_id)
  have i : Injective (fun y => f (0,y)) := fun _ _ e => (Prod.mk.inj (h.injective e)).2
  have j : IsJordanCurve J := isJordanCurve_iff.mpr
    ⟨(c.isClosedEmbedding i).isEmbedding.toHomeomorph.symm.trans (AddCircle.homeomorphCircle one_ne_zero)⟩
  have off {q : Cylinder} (ne : q.1 ≠ 0) : f q ∉ J := fun ⟨_,e⟩ => ne (congrArg Prod.fst (h.injective e.symm))
  obtain ⟨U,V,a,m⟩ := shores j (off (q := (1,0)) one_ne_zero)
  have pos : f '' (Ioi 0 ×ˢ univ) ⊆ V := a.right.absorb
    ((isPreconnected_Ioi.prod isPreconnected_univ).image _ h.continuous.continuousOn)
    (by rintro _ ⟨p,hp,rfl⟩; exact off (ne_of_gt hp.1))
    ⟨_,mem_image_of_mem _ (show ((1,0) : Cylinder) ∈ Ioi 0 ×ˢ univ from ⟨one_pos,trivial⟩),m⟩
  have contains : f (0,0) ∈ closure U := (a.first.symm.subset (mem_range_self _)).1
  obtain ⟨_,⟨p,rfl⟩,u⟩ := mem_closure_iff_nhds.mp contains _
    (h.isOpen_range.mem_nhds (mem_range_self (0,0)))
  have lt : p.1 < 0 := lt_of_not_ge fun k => (lt_or_eq_of_le k).elim
    (fun l => disjoint_left.mp a.apart u (pos ⟨p,⟨l,trivial⟩,rfl⟩))
    (fun e => a.left.off u ⟨p.2,congrArg f (Prod.ext e rfl)⟩)
  have neg : f '' (Iio 0 ×ˢ univ) ⊆ U := a.left.absorb
    ((isPreconnected_Iio.prod isPreconnected_univ).image _ h.continuous.continuousOn)
    (by rintro _ ⟨q,hq,rfl⟩; exact off (ne_of_lt hq.1)) ⟨_,⟨p,⟨lt,trivial⟩,rfl⟩,u⟩
  let A : Seam := ⟨J,fun b => if b then V else U,j,a⟩
  refine ⟨A,⟨f,h,rfl,?_⟩,rfl⟩
  rintro q (_|_)
  · change f q ∈ U ↔ 0 < -q.1
    rw [neg_pos]
    exact ⟨fun k => lt_of_not_ge fun l => (lt_or_eq_of_le l).elim
      (fun l => disjoint_left.mp a.apart k (pos ⟨q,⟨l,trivial⟩,rfl⟩))
      (fun e => a.left.off k ⟨q.2,congrArg f (Prod.ext e rfl)⟩),fun l => neg ⟨q,⟨l,trivial⟩,rfl⟩⟩
  change f q ∈ V ↔ 0 < q.1
  exact ⟨fun k => lt_of_not_ge fun l => (lt_or_eq_of_le l).elim
    (fun l => disjoint_left.mp a.apart (neg ⟨q,⟨l,trivial⟩,rfl⟩) k)
    (fun e => a.right.off k ⟨q.2,congrArg f (Prod.ext e.symm rfl)⟩),fun l => pos ⟨q,⟨l,trivial⟩,rfl⟩⟩

variable {A T : Seam} (B : Equator A) (E : Equator T) {x : Sphere}

lemma misses (h : x ∉ range B.f) : x ∉ A.J := fun m => by
  obtain ⟨y,rfl⟩ := B.wall.symm.subset m; exact h (mem_range_self _)

lemma at_infinity {r : ℝ} (same : range E.f = range B.f)
    (agree : ∀ p, r < |p.1| → ∀ b, B.f p ∈ A.side b → B.f p ∈ T.side b)
    (omitted : x ∉ range B.f) {b} (old : x ∈ A.side b) : x ∈ T.side b := by
  let K := B.f '' (Set.Icc (-r) r ×ˢ univ)
  let M := A.side b ∩ T.side (!b)
  have eq : M ∩ (range B.f)ᶜ = M ∩ Kᶜ := by
    refine subset_antisymm (inter_subset_inter_right _
      (compl_subset_compl.mpr (image_subset_range _ _))) ?_
    rintro _ ⟨⟨a,t⟩,n⟩
    refine ⟨⟨a,t⟩,?_⟩
    rintro ⟨p,rfl⟩
    exact T.opposite (agree p (lt_of_not_ge (fun le => n ⟨_,⟨abs_le.mp le,trivial⟩,rfl⟩)) _ a) t
  have op : IsOpen (M ∩ (range B.f)ᶜ) := eq.symm ▸
    (((A.reg _).op.inter (T.reg _).op).inter
      ((isCompact_Icc.prod isCompact_univ).image B.emb.continuous).isClosed.isOpen_compl)
  have cl : IsClosed (M ∩ (range B.f)ᶜ) := by
    rw [← closure_eq_iff_isClosed]
    refine subset_antisymm ?_ subset_closure
    intro z hz
    have n := closure_minimal (s := M ∩ (range B.f)ᶜ) inter_subset_right
      B.emb.isOpen_range.isClosed_compl hz
    obtain ⟨u,v⟩ := closure_inter_subset_inter_closure _ _ (closure_mono inter_subset_left hz : z ∈ closure M)
    refine ⟨⟨by_contra fun h => B.misses n ((A.reg b).surround
      ⟨u,fun l => h (interior_subset l)⟩),by_contra fun h => E.misses (same ▸ n)
      ((T.reg _).surround ⟨v,fun l => h (interior_subset l)⟩)⟩,n⟩
  have no : x ∉ T.side (!b) := by
    intro h
    let _ : PreconnectedSpace Sphere := Subtype.preconnectedSpace
      (isConnected_sphere (by rw [← finrank_eq_rank]; simp [Space]) 0 zero_le_one).2
    have full := IsClopen.eq_univ ⟨cl,op⟩ ⟨x,⟨old,h⟩,omitted⟩
    exact (full.symm.subset (mem_univ (B.f (0,0)))).2 (mem_range_self _)
  have k := T.all (E.misses (same ▸ omitted))
  cases b
  · exact k.resolve_right no
  exact k.resolve_left no

variable {I : Type} {S : Strings I} {W : Set Sphere} {P : Adapted A S} (H : Relief P W)

lemma move (d : ℝ) : ∃ (T : Seam) (E : Equator T), E.f = H.f d ∧
    (∀ p b, P.f p ∈ T.side b ↔ 0 < signed b (p.1 + d*H.h p.2)) ∧
    ∀ x ∉ range P.f, ∀ b, x ∈ A.side b → x ∈ T.side b := by
  obtain ⟨T,E,f⟩ := of_embedding (H.emb d)
  have rule (p b) : P.f p ∈ T.side b ↔ 0 < signed b (p.1 + d*H.h p.2) := by
    have e := E.side ((H.slide d).symm p) b
    rw [f,Relief.f,comp_apply,Homeomorph.apply_symm_apply] at e
    exact e
  refine ⟨T,E,f,rule,fun _ h _ v => at_infinity P.toEquator E (r := |d| * ‖H.h‖) ?_ ?_ h v⟩
  · rw [f,Relief.f,(H.slide d).surjective.range_comp]
  intro p hp b m
  have le : |d * H.h p.2| < |p.1| := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (H.h.norm_coe_le_norm _) (abs_nonneg _)).trans_lt hp
  rw [rule]; rw [P.side] at m
  cases b
  · change 0 < -p.1 at m
    rw [abs_of_neg (neg_pos.mp m)] at le
    exact neg_pos.mpr (by linarith [(abs_lt.mp le).2])
  change 0 < p.1 at m
  rw [abs_of_pos m] at le
  change 0 < p.1 + d * H.h p.2; linarith [(abs_lt.mp le).1]

#print axioms of_embedding
#print axioms move

end Diao.Plot.Equator
end
