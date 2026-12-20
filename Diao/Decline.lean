module

public import Diao.Registrar

/-! At the upper side of a split window the first coordinate along
the new rim is the old horizontal coordinate. Swapping the axes
reverses orientation, so the old tape must have a decreasing lift. -/

@[expose] public section

open Function Set Topology Filter

noncomputable section
namespace Diao.Material.Caps.Route.Slice.Stage
open Diagram (Grid)
open Rack

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} {R : C.Route q} {r : ℝ} {L : R.Slice r} (S : L.Stage)

def readX (t : ℝ) := S.u.axis (t*aperture S.m)
def high (j) := S.P.mid (.inr j) + L.d

lemma display_slot (j : R.Fork) {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (-1/4)) :
    L.s.H.symm (S.display (S.B.sample S.T (.inr (S.slots j)) t)) = S.chart (S.readX t,S.high j) := by
  let i := S.P.bin (.inr j)
  have h := S.B.lane_bounds i (show |S.B.site i + aperture S.m - S.B.site i| ≤ aperture S.m by
    rw [add_sub_cancel_left,abs_of_pos S.B.hole_pos])
  refine (S.top _ _ (S.sample_in (.inr (S.slots j)) ht) h).trans (congrArg S.chart (Prod.ext rfl ?_))
  exact S.a.borders _ j true

lemma below (j : R.Fork) {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (-1/4)) :
    Bearing.Side (S.chart ∘ Prod.swap) (Paint.Radial.disk (C.k j) 1) (S.high j) (S.readX t) := by
  let l := S.P.mid (.inr j)-L.d
  have x : S.readX t ∈ Ioo (-r) r := abs_lt.mp ((S.u.strict _).mpr (abs_lt.mpr (by
    have m := S.B.hole_pos; constructor <;> nlinarith [ht.1,ht.2])))
  have y : S.high j ∈ Ioo l 1 := ⟨by unfold high l; linarith [S.slim.width],(S.slim.bounds _).2⟩
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).eventually_mem (show (S.high j,S.readX t) ∈
    Ioo l 1 ×ˢ Ioo (-r) r from ⟨y,x⟩)] with z hz
  have k : z.1 ∈ Ico (0:ℝ) 1 := ⟨((sub_pos.mpr (S.slim.bounds _).1).trans hz.1.1).le,hz.1.2⟩
  rw [← L.original,mem_preimage]
  change L.s.H (L.s.H.symm (S.line (z.2,z.1))) ∈ L.A j ↔ _
  rw [L.s.H.apply_symm_apply,(S.slot (z := (z.2,z.1)) k j).1]
  exact ⟨fun m => m.2.2,fun h => ⟨Ioo_subset_Icc_self hz.2,hz.1.1.le,h⟩⟩

theorem reflected (h : C.Guided) (j : R.Fork) :
    ∃ k, Letter (S.circle (.inr (S.slots j))) p.r j.val.val (clock false k) := by
  refine Letter.reversed (p.names j) (S.circle_emb _) (S.short_range j) (S.circle_ink _) ?_
  intro F inc read
  obtain ⟨f,m,_,w⟩ := S.probe (.inr (S.slots j))
  have c : Continuous S.readX := S.u.axis.continuous.comp (continuous_id.mul continuous_const)
  have i : StrictMono S.readX := fun _ _ z => S.u.axis.strictMono (mul_lt_mul_of_pos_right z S.B.hole_pos)
  refine (S.bearing.swap.mp ?_) S.direct
  refine (h j).test (S.bearing.change (Homeomorph.prodComm ℝ ℝ)) (x := S.high j) (s := -3/8)
    c i (inc.comp m) ?_
  have k : (-3/8:ℝ) ∈ Ioo (-1/2) (-1/4) := by constructor <;> norm_num
  filter_upwards [isOpen_Ioo.eventually_mem k] with t a
  have ht := Ioo_subset_Icc_self a
  exact ⟨(S.display_slot j ht).symm.trans ((w t ht).symm.trans (read _)),S.below j ht⟩

abbrev Starts := ∀ l : S.Slots, Fin (S.T.count (.inr l)+1)

theorem start (h : C.Guided) : ∃ k : S.Starts, ∀ i, Letter (S.circle (.inr i)) p.r
    (S.slots.symm i).val.val (clock false (k i)) := by
  have each (i : S.Slots) : ∃ k, Letter (S.circle (.inr i)) p.r
      (S.slots.symm i).val.val (clock false k) := by
    obtain ⟨j,rfl⟩ := S.slots.surjective i
    rw [Equiv.symm_apply_apply]; exact S.reflected h j
  exact Classical.axiomOfChoice each

#print axioms start

end Diao.Material.Caps.Route.Slice.Stage
end
