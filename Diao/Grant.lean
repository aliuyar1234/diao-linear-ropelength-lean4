module

public import Diao.Decline

/-! Number the windows of each child by its large end and the
unsplit windows assigned to its shore, including empty windows. -/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao.Material.Caps.Route
open Surgery (Sphere)

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} (R : C.Route q) {r : ℝ}

lemma side_iff (j : R.Whole) (b) : R.side j = b ↔ C.pole j ∈ R.T.side b := by
  refine ⟨fun h => h ▸ R.ashore j,fun h => ?_⟩
  have k := R.ashore j
  cases e : R.side j <;> cases b <;> rw [e] at k <;> exact (R.T.opposite h k).elim

lemma number_kept (b) : Nat.card (R.Keep b) = (C.pole ⁻¹' R.T.side b).ncard := by
  let e : R.Keep b ≃ ↥(C.pole ⁻¹' R.T.side b) := {
    toFun j := ⟨j.val.val,(R.side_iff _ _).mp j.property⟩
    invFun i := ⟨⟨i.val,(R.T.reg b).off i.property⟩,(R.side_iff _ _).mpr i.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Nat.card_congr e).trans (Nat.card_coe_set_eq _)

def number (b) : Fin (R.counts b).windows ≃ Option (R.Keep b) := by
  let _ := Fintype.ofFinite (R.Keep b)
  refine (Finite.equivFinOfCardEq ?_).symm
  rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,R.number_kept]; rfl

def ticket (b) (j : Option (R.Keep b)) := ((R.number b).symm j).val

def berth (j : R.Whole) : R.Keep (R.side j) := ⟨j,rfl⟩

abbrev stays := Fin (Nat.card R.Whole)
def list : R.stays ≃ R.Whole := (Finite.equivFin R.Whole).symm

namespace Slice.Stage
variable {R} {L : R.Slice r} (S : L.Stage)

def ticks (b) : Option (R.Keep b) → ℕ
  | none => S.lengthAt b
  | some j => p.n j.val

def assign (b) : ∀ i, Label (S.ticks b i) → Sphere
  | none => S.long b
  | some j => L.roll j.val (2*L.t j.val)

lemma channels (h : C.Guided) (b i) : Nonempty (Channel D (L.hole b i) (S.assign b i)) := by
  cases i with
  | none => exact S.long_channel b
  | some j => exact L.small_channel _ h

structure Children where
  w : Bool → Material g
  ready : ∀ b, (w b).Ready
  child : ∀ b, (w b).U = L.child b
  windows : ∀ b, (w b).h = (R.counts b).windows
  rim : ∀ b i, ∀ j : Fin (w b).h, j.val = R.ticket b i → (w b).rim j = frontier (L.hole b i)
  labels : ∀ b i z, (w b).r (R.ticket b i) (S.assign b i z) ⟨S.ticks b i,z⟩

theorem children (safe : g.Buffered p.U) (h : C.Guided) : Nonempty S.Children := by
  let make (b) : Punch D (L.child b) (L.hole b) (S.assign b) :=
    ⟨fun i => (S.channels h b i).some,L.separated b,L.holes b⟩
  choose w a c n k using fun b => (make b).realize (L.safe_child safe b) (R.number b)
  exact ⟨w,a,c,n,fun b i => (k b i).1,fun b i => (k b i).2⟩

namespace Children
variable {S} (Y : S.Children)

def f (v : Gate) := v.elim p Y.w

lemma triple_eq : Y.f = triple p (Y.w false) (Y.w true) := by funext v; rcases v with _|(_|_) <;> rfl

lemma wide_rim (j : R.Whole) : range (L.roll j (2*L.t j)) =
    frontier (L.hole (R.side j) (some (R.berth j))) := by
  change _ = frontier (L.s.H ⁻¹' L.wide j)
  rw [wide,L.iris_edge j (L.doubled j),← (L.dial j).surjective.range_comp (fun y =>
    L.iris j (Real.log (2*L.t j),y))]
  exact congrArg range (funext fun _ => (L.iris_roll j (L.doubled j) _).symm)

end Children

#print axioms children

end Slice.Stage
end Diao.Material.Caps.Route
end
