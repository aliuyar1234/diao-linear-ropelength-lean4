module

public import Diao.Seam
import Mathlib.Data.Set.Card.Arithmetic

/-! Charge a wall displaced only into its false side. Wall crossings
remain on the true side. Assign each old end by its spoke, so a spoke
on the wall goes to the true side as well. A half-edge is charged only
when it leaves a non-pole wall vertex into the false side. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao
open Surgery (Sphere)

namespace Plot.Seam

variable (A : Seam) {I : Type} (S : Strings I) (W : Set Sphere)

def entrances := {u : Bool × I | S.foot u ∈ A.J \ W ∧ S.middle u.2 ⊆ A.side false}

theorem charge [Finite I] (degree : ∀ {z}, z ∉ W → (S.atPoint z).ncard ≤ 4) :
    (A.entrances S W).ncard ≤ A.cost S * 4 := by
  classical
  let fin := (S.fin.inter_of_left A.J).sdiff (t := W)
  have hits : A.entrances S W ⊆ ⋃ z ∈ fin.toFinset, S.atPoint z := by
    intro u h
    exact mem_iUnion₂.mpr ⟨_,fin.mem_toFinset.mpr ⟨⟨S.foot_mem u,h.1.1⟩,h.1.2⟩,rfl⟩
  refine (ncard_le_ncard hits).trans ((Finset.set_ncard_biUnion_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ ∈ fin.toFinset, 4 := Finset.sum_le_sum fun _ h => degree (fin.mem_toFinset.mp h).2
    _ = ((S.X ∩ A.J) \ W).ncard * 4 := by simp [ncard_eq_toFinset_card _ fin]
    _ ≤ _ := Nat.mul_le_mul_right _ (ncard_le_ncard sdiff_subset (S.fin.inter_of_left _))

theorem bill {n} (f : Fin n ↪ Sphere) (at_node : ∀ i, f i ∈ S.X) (b : Bool)
    {T : Set (Fin n)} (located : ∀ i ∈ T, f i ∉ A.side (!b)) :
    T.ncard ≤ (f ⁻¹' A.side b).ncard + A.cost S := by
  have sub : T ⊆ f ⁻¹' A.side b ∪ f ⁻¹' (S.X ∩ A.J) := by
    intro i m
    by_cases v : f i ∈ A.J
    · exact .inr ⟨at_node i,v⟩
    left
    have k := located i m
    cases b
    · exact (A.all v).resolve_right k
    exact (A.all v).resolve_left k
  exact (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans (Nat.add_le_add_left
    (ncard_le_ncard_of_injOn f (fun _ h => h) f.injective.injOn (S.fin.inter_of_left _)) _))

end Plot.Seam

namespace Material.Caps

variable {D : Diagram} {g : D.Guard} {p : Material g} (C : Caps p) (E : D.Edges p.ends)

def pins : Pins p.size Sphere :=
  ⟨⟨p.centre,p.centre_inj⟩,⟨p.mark,p.mark_inj⟩,⟨C.pole,C.pole_inj⟩⟩

theorem wall : ∃ A : Plot.Seam, A.Good (C.rods E) C.pins := by
  refine (C.rods E).measure C.pins (D.upper 0)
    (range_subset_iff.mpr fun i => .inl (p.centre_mem E i))
    (range_subset_iff.mpr fun i => .inl (p.mark_mem E i)) subset_union_right ?_
  have bound := C.small E
  have same : p.size.windows = p.h := rfl
  unfold Counts.order; omega

variable (A : Plot.Seam)

def toll := (A.entrances (C.rods E) (range C.pole)).ncard

def handed (p : Material g) (A : Plot.Seam) (b : Bool) :=
  {i | p.centre i ∈ A.side false ↔ b = false}

def claimed (b : Bool) :=
  {i | (C.rods E).middle (.inr i) ⊆ A.side false ↔ b = false}

def cutSize (b : Bool) : Counts := ⟨(handed p A b).ncard,(C.claimed E A b).ncard + C.toll E A,
  (C.pole ⁻¹' A.side b).ncard + 1⟩

lemma toll_le : C.toll E A ≤ A.cost (C.rods E) * 4 := by
  let _ := finite E
  exact A.charge _ _ (C.fork E)

lemma assigned (along : A.Along (C.rods E)) (i) {b} (m : p.mark i ∈ A.side b) :
    i ∈ C.claimed E A b := by
  have u := A.near _ along ((C.rods E).arcs (.inr i)).ends_mem.2 m
  cases b
  · exact iff_of_true u rfl
  refine iff_of_false (fun h => ?_) (Ne.symm Bool.false_ne_true)
  obtain ⟨z,hz⟩ := (C.rods E).middle_nonempty (.inr i)
  exact A.opposite (u hz) (h hz)

theorem budget {m : ℝ} (ok : A.Good (C.rods E) C.pins) (hm : 1 ≤ m) (hs : p.size.weight ≤ m) (b) :
    Side p.size (C.cutSize E A b) m (C.pins.mass (A.side b)) := by
  have fee := ok.2.2.2 m hm hs
  have crosses := A.bill (C.rods E) C.pins.crossing (fun i => .inl (p.centre_mem E i)) b
    (T := handed p A b) (by
      intro i h k
      change p.centre i ∈ A.side false ↔ b = false at h
      cases b
      · exact A.opposite (h.mpr rfl) k
      exact Bool.false_ne_true (h.mp k).symm)
  have ends := A.bill (C.rods E) C.pins.first (fun i => .inl (p.mark_mem E i)) b
    (T := C.claimed E A b) (by
      intro i h k
      have d := C.assigned E A ok.1 i k
      unfold claimed at h d; simp only [mem_ofPred_eq] at h d
      cases b
      · exact Bool.false_ne_true (d.mp (h.mpr rfl)).symm
      exact Bool.false_ne_true (h.mp (d.mpr rfl)).symm)
  refine ⟨_,_,_,?_,?_,rfl,?_,?_,le_rfl⟩
  · simpa only [Nat.card_fin] using (C.pins.first ⁻¹' A.side b).ncard_le_card
  · simpa only [Nat.card_fin] using (C.pins.window ⁻¹' A.side b).ncard_le_card
  · have h := Nat.cast_le (α := ℝ) |>.mpr crosses
    rw [Nat.cast_add] at h; exact h.trans (add_le_add_right fee _)
  have h := Nat.cast_le (α := ℝ) |>.mpr ends
  have ht := Nat.cast_le (α := ℝ) |>.mpr (C.toll_le E A)
  dsimp only [cutSize]
  push_cast at h ht ⊢
  linarith only [h,ht,fee,show 0 ≤ m^(1/2:ℝ) by positivity]

#print axioms wall
#print axioms toll_le
#print axioms budget

end Material.Caps
end Diao
end
