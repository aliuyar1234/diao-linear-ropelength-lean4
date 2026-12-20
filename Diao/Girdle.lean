module

public import Diao.Rounds

/-! Continue the coordinates past the two ends of the field. At every
level between r and 3r the shadow has exactly the same angular set. -/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao
open Plot (Phase Cylinder)

def Plot.Pencil.skew (a : Plot.Pencil) (p : Cylinder) : Cylinder := (p.1,a.angle p.1 p.2)

lemma Plot.Pencil.skew_emb (a : Plot.Pencil) : IsOpenEmbedding a.skew := by
  have c : Continuous a.skew := continuous_fst.prodMk a.continuous
  have e : IsProperMap a.skew := isProperMap_of_comp_of_t2 c continuous_fst
    (show IsProperMap (Prod.fst : Cylinder → ℝ) from isProperMap_fst_of_compactSpace)
  have i : Injective a.skew := by
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    exact Prod.ext rfl ((a.bij _).1 h)
  apply (IsClosedEmbedding.of_continuous_injective_isClosedMap c i e.isClosedMap).isEmbedding.isOpenEmbedding_of_surjective
  rintro ⟨x,z⟩
  obtain ⟨y,rfl⟩ := (a.bij x).2 z
  exact ⟨(x,y),rfl⟩

lemma clock.marked {n : ℕ} (b) (k : Fin (n+1)) (x) : clock b k x ∈ range label ↔ x ∈ range label := by
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨j,rfl⟩ := (Stamp.order_bij b k).2 i
    exact ⟨j,(clock b k).injective ((clock.tick b k j).trans e)⟩
  rintro ⟨i,rfl⟩; exact ⟨_,(clock.tick b k i).symm⟩

namespace Material.Caps.Route.Slice.Stage
open Signals Rack

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} {R : C.Route q} {r : ℝ} {L : R.Slice r} (S : L.Stage) (b : Bool)

def endMap (z : Cylinder) := S.map (S.a.skew (signed b z.1,z.2))

lemma end_emb : IsOpenEmbedding (S.endMap b) := by
  cases b
  · exact (S.open_map.comp S.a.skew_emb).comp ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl Phase)).isOpenEmbedding
  exact S.open_map.comp S.a.skew_emb

lemma chart_side (x y) : S.chart (signed b x,y) ∈ L.hole b none ↔ x ≤ 2*r := by
  change L.s.H (L.s.H.symm (R.E.f (signed b x,S.e y))) ∉ interior (R.E.beyond (2*r) b) ↔ _
  rw [L.s.H.apply_symm_apply,R.E.further,signed_twice,not_lt]

lemma end_side (z) : S.endMap b z ∈ L.hole b none ↔ z.1 ≤ 2*r := by
  change L.s.H (L.s.H.symm (R.E.f (signed b z.1,_))) ∉ interior (R.E.beyond (2*r) b) ↔ _
  rw [L.s.H.apply_symm_apply,R.E.further,signed_twice,not_lt]

lemma end_rim : frontier (L.hole b none) = range (fun y => S.endMap b (2*r,y)) := by
  rw [L.long_rim,R.E.on_rim,L.pull,← range_comp]
  exact ((S.e.surjective.comp (S.a.bij (signed b (2*r))).2).range_comp _).symm

def sounds (b) (z : Phase) := ∃ i, ∃ v ∈ S.P.rate i b,
  (azimuth S.w (S.P.place S.B b (S.P.bin i) (i,v)) : Phase) = z

lemma end_path {x} (m : x ∈ Ioo r (3*r)) (z) :
    S.endMap b (x,z) ∈ D.upper '' D.knot ↔ S.sounds b z := by
  obtain ⟨y,hy,rfl⟩ := AddCircle.eq_coe_Ico z
  let t := signed b x
  let w := S.a.y t y
  have side : 0 ≤ signed b t := by rw [show t = _ from rfl,signed_twice]; exact L.slim.pos.le.trans m.1.le
  have abs : |t| = x := by rw [show t = _ from rfl,abs_signed,abs_of_pos (L.slim.pos.trans m.1)]
  have k := abs.trans_le m.2.le
  have inY : w ∈ Ico (0:ℝ) 1 := S.a.inside _ hy
  have see : S.line (t,w) ∈ visible L.A := (S.seen inY k).mpr fun j a =>
    (m.1.trans_eq abs.symm).not_ge (inner_box _ _ |>.mp a).1.le
  have eq : S.endMap b (x,y) = L.s.H.symm (S.line (t,w)) := by
    change S.map (t,S.a.angle t y) = S.map (t,(w : Phase)); rw [S.a.coe _ hy]
  rw [eq,L.s.ink see,S.lines _ k _ (Ico_subset_Icc_self inY) b side (fun _ e => by
    have lt := L.slim.pos.trans m.1; rw [(Prod.mk.inj e).1,abs_zero] at abs; exact lt.ne abs)]
  have wire (i v) (a : v ∈ S.P.rate i b) :
      w = S.P.mid i+v*t ↔ (azimuth S.w (S.P.place S.B b (S.P.bin i) (i,v)) : Phase) = (y : Phase) := by
    have n : (i,v) ∈ S.P.group b (S.P.bin i) := ⟨rfl,a⟩
    have u := S.B.lane_bounds _ ((S.B.band_iff _ _).mp (place_in n S.cap)).le
    have v := Ioo_subset_Ico_self (azimuth_bounds S.B.endFace.pos u)
    rw [← S.a.wires t k b side _ _ n (fun _ => m.1.le.trans_eq abs.symm)]
    exact ⟨fun e => congrArg _ ((S.a.inc t).injective e).symm,
      fun e => congrArg (S.a.y t) (Paint.Circular.inj v hy e).symm⟩
  exact exists_congr fun i => exists_congr fun v => and_congr_right (wire i v)

abbrev lengthAt := S.T.count (.inl b)

def long : Label (S.lengthAt b) → Surgery.Sphere := S.circle (.inl b) ∘ (clock b 0).symm

lemma long_at (x) : S.long b (clock b 0 x) = S.circle (.inl b) x := by rw [long,comp_apply,Homeomorph.symm_apply_apply]

lemma long_marks (x) : S.long b x ∈ D.upper '' D.knot ↔ x ∈ range label := by
  obtain ⟨y,rfl⟩ := (clock b (0 : Fin (S.lengthAt b + 1))).surjective x
  rw [S.long_at,S.circle_ink,clock.marked]

lemma end_angle : ∃ e : Label (S.lengthAt b) ≃ₜ Phase, ∀ z, S.endMap b (2*r,e z) = S.long b z := by
  apply parametrize ((S.circle_emb _).comp (clock b 0).symm.isEmbedding)
    ((S.end_emb b).isEmbedding.comp (isEmbedding_prodMkRight _))
  rw [(clock _ _).symm.surjective.range_comp,S.long_range,S.end_rim]; rfl

#print axioms end_path

end Material.Caps.Route.Slice.Stage
end Diao
end
