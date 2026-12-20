module

public import Diao.Ports
public import Mathlib.Order.Sigma

/-!
The end faces of the central join. The two lists of occupancies are
independent. Enumerate either end by the lexicographic sum of its slots.
At slots with the same occupancy this gives the same physical marks,
even if all previous slots differ.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

structure Rack (R k : ℕ) (D : ℝ) where
  positive : 0 < R
  room : 1000*L R ≤ D
  site : Fin k → ℝ
  width : ∀ i, |site i| ≤ D/8
  pitch : ∀ i j, i < j → site i + 100*L R ≤ site j

variable {R k t h : ℕ} {D : ℝ}

namespace Rack

def make (hr : 0 < R) (ht : t ≤ h) : Rack R (2*t+1) (1000*(h+2:ℝ)*L R) where
  positive := hr
  room := by nlinarith [show 0 ≤ L R by unfold L; positivity,Nat.cast_nonneg (α := ℝ) h]
  site i := 100*L R*(i.val-t:ℝ)
  width i := by
    have hi : (i.val:ℝ) ≤ 2*t := by exact_mod_cast (show i.val ≤ 2*t by omega)
    have le : (t:ℝ) ≤ h := by exact_mod_cast ht
    have abs : |(i.val:ℝ)-t| ≤ h := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val],by linarith⟩
    have p : 0 < L R := by unfold L; positivity
    rw [abs_mul,abs_of_pos (by positivity : 0 < 100*L R)]
    exact (mul_le_mul_of_nonneg_left abs (by positivity)).trans (by
      linarith [mul_nonneg p.le (Nat.cast_nonneg (α := ℝ) h)])
  pitch i j lt := by
    have le : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast lt
    linarith [mul_le_mul_of_nonneg_left le (show 0 ≤ L R by unfold L; positivity)]

variable (B : Rack R k D)

include B in
lemma scale : 1000 ≤ L R ∧ 1000*L R ≤ D := by
  have r : (1:ℝ) ≤ R := by exact_mod_cast B.positive
  exact ⟨by unfold L; linarith,B.room⟩

lemma strict : StrictMono B.site := by
  intro i j lt; linarith [B.pitch i j lt,B.scale.1]

lemma far {i j : Fin k} (ne : i ≠ j) : 100*L R ≤ |B.site i-B.site j| := by
  rcases ne.lt_or_gt with h|h
  · exact le_trans (by linarith [B.pitch i j h]) (neg_le_abs _)
  exact le_trans (by linarith [B.pitch j i h]) (le_abs_self _)

def bank (x : ℝ) : Bank R where
  sites := Finset.univ.image (fun i => x+B.site i)
  spacing := by
    simp only [Finset.mem_image]
    rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ ne
    have f := B.far (show i ≠ j from fun e => ne (by rw [e]))
    rw [add_sub_add_left_eq_sub]
    unfold L at f; linarith [Nat.cast_nonneg (α := ℝ) R]

def endFace : Face R D where
  toBank := B.bank D
  positive := B.positive
  room := by linarith [show 1000*R = L R from rfl,B.scale.1,B.room]
  ends := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨a,b⟩ := abs_le.mp (B.width i)
    have r := B.room; unfold L at r
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) R]

def roof := (B.bank 0).relief

lemma at_end (y) : B.endFace.relief (D+y) = B.roof y := by
  have inj (x : ℝ) : Injective (fun i => x+B.site i) :=
    fun _ _ e => B.strict.injective (add_left_cancel e)
  simp only [endFace,roof,Bank.relief,bank]
  rw [Finset.sum_image (inj D).injOn,Finset.sum_image (inj 0).injOn]
  simp only [add_sub_add_left_eq_sub,zero_add]

lemma at_slot (j : Fin k) {y : ℝ} (hy : |y| ≤ 2*L R) :
    B.roof (B.site j+y) = Slot.comb R y := by
  simp only [roof,Bank.relief,bank]
  have inj : Injective (fun i => 0+B.site i) := fun _ _ e => B.strict.injective (add_left_cancel e)
  rw [Finset.sum_image inj.injOn,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [zero_add,add_sub_cancel_left]
  intro i _ ne
  apply Slot.off
  rw [zero_add]
  have q := abs_sub_le (B.site j) (B.site j+y) (B.site i)
  rw [abs_sub_comm (B.site j) (B.site j+y),add_sub_cancel_left] at q
  have h := B.far ne.symm
  unfold L at hy h; linarith [Nat.cast_nonneg (α := ℝ) R]

lemma marked (j : Fin k) {i : ℕ} (hi : i < R*R) :
    B.roof (B.site j+Slot.x R i) = Slot.z R i := by
  obtain ⟨a,b⟩ := (Slot.bounds B.positive hi).2.2
  rw [B.at_slot j (by rw [abs_of_nonneg a]; unfold L; linarith),Slot.marked B.positive hi]

abbrev ListOf (N : Fin k → ℕ) := Lex (Σ j, Fin (N j))

def enumeration (N : Fin k → ℕ) : Fin (∑ j, N j) ≃o ListOf N :=
  Fintype.orderIsoFinOfCardEq _ (by simp [ListOf,Fintype.card_sigma])

def port (N : Fin k → ℕ) (h : ∀ j, N j ≤ R*R) : Window (∑ j, N j) where
  R := R
  S := D
  face := B.endFace
  seat i := let p := enumeration N i; ⟨D+B.site p.1,false,p.2.val⟩
  fits := by
    constructor
    · intro i
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),(enumeration N i).2.isLt.trans_le (h _)⟩
    intro i j lt
    have before (a b : ListOf N) (ab : a < b) : Seat.Before
        ⟨D+B.site a.1,false,a.2.val⟩ ⟨D+B.site b.1,false,b.2.val⟩ := by
      cases ab with
      | left _ _ e => exact .inl (add_lt_add_right (B.strict e) _)
      | right _ _ e => exact .inr ⟨rfl,rfl,e⟩
    exact before _ _ ((enumeration N).strictMono lt)
  start := 0

theorem entry (N : Fin k → ℕ) (h : ∀ j, N j ≤ R*R) (j : Fin k) (i : Fin (N j)) :
    let W := B.port N h
    let l := (enumeration N).symm (toLex ⟨j,i⟩)
    Square.marks W.S W.marks l = (B.site j + Slot.x R i,D + Slot.z R i) := by
  have hi := i.isLt.trans_le (h j)
  have p : 0 < D := B.endFace.pos
  obtain ⟨a,b⟩ := (Slot.bounds B.positive hi).2.2
  obtain ⟨u,v⟩ := abs_le.mp (B.width j)
  have d := B.room; unfold L at d
  have w : D+B.site j+Slot.x R i ∈ Icc (D/2) (3*D/2) := by constructor <;> linarith
  have z : |Slot.z R i| ≤ D/8 := by
    rw [abs_le]; constructor <;> linarith [(Slot.tooth B.positive i).1,
      (Slot.tooth B.positive i).2,(Slot.height B.positive).2]
  let l := (enumeration N).symm (toLex ⟨j,i⟩)
  have seat : (B.port N h).seat (Window.index (B.port N h).start l) =
      ⟨D+B.site j,false,i.val⟩ := by
    rw [show (B.port N h).start = 0 from rfl,Window.index_zero]
    exact congrArg (fun a : ListOf N => Seat.mk (D+B.site a.1) false a.2.val)
      ((enumeration N).apply_symm_apply _)
  dsimp only
  rw [Window.same_position,seat]
  change Square.place D (D+B.site j+Slot.x R i) (Slot.z R i) = _
  rw [Square.straight p w z]; congr 1; ring

end Rack

#print axioms Rack.make
#print axioms Rack.at_slot
#print axioms Rack.marked
#print axioms Rack.entry

end Diao
end
