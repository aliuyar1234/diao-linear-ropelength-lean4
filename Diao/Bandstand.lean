module

public import Diao.Walkway

/-! One sufficiently large rack suffices. Fit the marked field onto
the parallel band with the interiors of the split windows removed. -/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao.Material.Caps.Route
open Surgery (Sphere)
open Diagram (Grid)
open Signals Rack

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} (R : C.Route q) {r : ℝ}

lemma forks : Nat.card R.Fork ≤ p.h := by
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective (Subtype.val : R.Fork → Fin p.h)
    Subtype.val_injective

lemma wholes : Nat.card R.Whole ≤ p.h := by
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective (Subtype.val : R.Whole → Fin p.h)
    Subtype.val_injective

namespace Slice
variable {R} (L : R.Slice r)

structure Stage extends L.Frame where
  m : ℕ
  pos : 0 < m
  room : p.size.ends ≤ m*m
  cap : P.Capacity m
  fit : ∀ a, (table cap).count a ≤ m*m
  u : Drum m (spanOf p.h m) r
  a : P.Reed (D := spanOf p.h m) (Rack.make pos R.forks) L.d r

theorem stage : Nonempty L.Stage := by
  obtain ⟨V⟩ := L.frame
  obtain ⟨m,hr,room,c,fit⟩ := V.P.large p.size.ends
  let B := Rack.make hr R.forks
  obtain ⟨u⟩ := B.drum L.slim.pos
  obtain ⟨a⟩ := Signals.build B c V.slim
  exact ⟨V,m,hr,room,c,fit,u,a⟩

namespace Stage
variable {L} (S : L.Stage)

abbrev w := spanOf p.h S.m
abbrev B : Rack S.m (2*Nat.card R.Fork+1) S.w := Rack.make S.pos R.forks
abbrev T := table S.cap
abbrev Deck := ↥(S.B.field S.T)

lemma compact : CompactSpace S.Deck := by
  let _ := isCompact_iff_compactSpace.mp (S.B.compact S.T)
  exact (S.B.slate S.T).compactSpace

lemma slot {z : Grid} (k : z.2 ∈ Ico (0:ℝ) 1) (j : R.Fork) :
    (S.line z ∈ L.A j ↔ z ∈ S.P.box L.d r j) ∧
    (S.line z ∈ interior (L.A j) ↔ z ∈ interior (S.P.box L.d r j)) := by
  have i : InjOn S.line (S.P.box L.d r j) := fun _ a _ b =>
    S.angular (Ioo_subset_Ico_self (S.slim.fits a)) (Ioo_subset_Ico_self (S.slim.fits b))
  have c : Continuous S.line := S.emb.continuous.comp Plot.continuous_wrap
  rw [S.split,← (Paint.inside (compact_box _) c.continuousOn i).1]
  have aux {s} (m : s ⊆ S.P.box L.d r j) : S.line z ∈ S.line '' s ↔ z ∈ s := by
    refine ⟨?_,mem_image_of_mem _⟩
    rintro ⟨x,h,e⟩; exact S.angular (Ioo_subset_Ico_self (S.slim.fits (m h))) k e ▸ h
  exact ⟨aux subset_rfl,aux interior_subset⟩

lemma seen {z : Grid} (k : z.2 ∈ Ico (0:ℝ) 1) (h : |z.1| ≤ 3*r) :
    S.line z ∈ visible L.A ↔ z ∈ S.P.remnant L.d r := by
  refine ⟨fun v j m => v (mem_iUnion.mpr ⟨j,(S.slot k j).2.mpr m⟩),fun v a => ?_⟩
  obtain ⟨j,m⟩ := mem_iUnion.mp a
  by_cases w : C.pole j ∈ R.T.J
  · exact v ⟨j,w⟩ ((S.slot k ⟨j,w⟩).2.mp m)
  let i : R.Whole := ⟨j,w⟩
  exact disjoint_left.mp (R.E.narrow _ (R.side i)) (L.away i (L.contains i (interior_subset m)))
    ⟨(z.1,S.e z.2),⟨abs_le.mp h,trivial⟩,rfl⟩

def display (x : Space) := S.f (S.u.point S.a.toPencil x)

lemma display_eq (x) : S.display x = S.line (S.a.grid S.u x) := by rw [display,S.a.point]; rfl

lemma display_bij : BijOn S.display (barrel S.w) (R.E.band (2*r)) := by
  rw [← S.band]
  exact (S.emb.injective.injOn.bijOn_image).comp (S.u.coords S.a.toPencil)

lemma display_iff {x} (m : x ∈ barrel S.w) : S.display x ∈ visible L.A ↔ x ∈ S.B.field S.T := by
  rw [S.display_eq,S.seen (S.a.range _ _) (by linarith [S.a.range_x S.u m,L.slim.pos]),S.a.field S.u S.cap m]

def deck (x : S.Deck) := L.s.H.symm (S.display x.val)

lemma deck_emb : IsEmbedding S.deck := by
  have c : ContinuousOn S.display (barrel S.w) := S.emb.continuous.comp_continuousOn (S.u.continuous _)
  have d : Continuous S.deck := L.s.H.symm.continuous.comp
    (continuousOn_iff_continuous_domRestrict.mp (c.mono (show S.B.field S.T ⊆ barrel S.w from sep_subset _ _)))
  let _ := S.compact
  exact (d.isClosedEmbedding (fun x y h => Subtype.ext (S.display_bij.injOn x.property.1 y.property.1
    (L.s.H.symm.injective h)))).isEmbedding

lemma deck_range : range S.deck = L.s.H ⁻¹' L.field := by
  ext y
  rw [mem_preimage]
  constructor
  · rintro ⟨x,rfl⟩
    rw [deck,L.s.H.apply_symm_apply]
    exact ⟨S.display_bij.mapsTo x.property.1,(S.display_iff x.property.1).mpr x.property⟩
  rintro ⟨m,h⟩
  obtain ⟨x,k,e⟩ := S.display_bij.surjOn m
  exact ⟨⟨x,(S.display_iff k).mp (e.symm ▸ h)⟩,L.s.H.symm_apply_eq.mpr e⟩

lemma deck_ink (x : S.Deck) : S.deck x ∈ D.upper '' D.knot ↔ x.val ∈ S.B.strokes S.T := by
  rw [deck,L.s.ink ((S.display_iff x.property.1).mpr x.property),S.display_eq]
  exact S.a.drawing S.u S.cap S.slim S.lines x.property

#print axioms deck_range
#print axioms deck_ink

end Stage
end Slice
end Diao.Material.Caps.Route
end
