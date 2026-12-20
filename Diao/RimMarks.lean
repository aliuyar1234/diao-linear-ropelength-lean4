module

public import Diao.Coupling

/-!
Read the two long collars of a join. Traverse both in the *same*
direction, irrespective of the view of their outward normals. Equality
of sets below includes the absence of unintended strands on each plane.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

variable {R k n : ℕ} {D x z : ℝ} {p : Space}

def signed (b : Bool) (x : ℝ) := if b then x else -x

lemma abs_signed (b : Bool) (x : ℝ) : |signed b x| = |x| := by cases b <;> simp [signed]

def Ledger.sizes (P : Ledger R k) (b : Bool) := if b then P.right else P.left

theorem Ledger.cap (P : Ledger R k) (b : Bool) : ∀ j, P.sizes b j ≤ R*R := by
  cases b; exact P.capL; exact P.capR

namespace Rack

variable (B : Rack R k D) (P : Ledger R k)

def portAt (b : Bool) := B.port (P.sizes b) (P.cap b)

def crown (j : Fin k) := Window.twins B.positive (P.capR j) (P.capL j)

def rail (x y : ℝ) : Space := !₂[x,y,0]

private lemma mirror_rail (x y : ℝ) : reflectX (rail x y) = rail (-x) y := by
  ext i; fin_cases i <;> rfl

lemma flat_side {j : Fin k} (h : p ∈ B.bends j n) : L R ≤ p 0 := by
  obtain ⟨_,_,_,_,e⟩ := mem_iUnion.mp h
  rw [add_zero] at e
  exact e.elim (fun h => h.1.ge) And.right

private lemma end_bend (j : Fin k) (h : L R < x) (hi : x ≤ D) :
    p ∈ B.bends j n ∧ p 0 = x ↔ ∃ i : Fin n, p = rail x (B.atY j i) := by
  constructor
  · rintro ⟨hp,e⟩
    obtain ⟨i,y,_,_,m⟩ := mem_iUnion.mp hp
    have z := (m.resolve_left (fun g => by linarith [g.1])).1
    refine ⟨i,?_⟩
    ext k; fin_cases k; exacts [e,y,z]
  rintro ⟨i,rfl⟩
  exact ⟨mem_iUnion.mpr ⟨i,rfl,hi,by change 0 ≤ 100*L R; linarith [B.size],
    .inr ⟨rfl,(add_zero _).trans_le h.le⟩⟩,rfl⟩

private lemma end_flat (j : Fin k) (b : Bool) (h : 2*L R ≤ x) (hi : x ≤ D) :
    p ∈ B.flat P j ∧ p 0 = signed b x ↔
    ∃ i : Fin (P.sizes b j), p = rail (signed b x) (B.atY j i) := by
  have hx : L R < x := by linarith [B.size]
  unfold flat
  split
  · cases b
    · change _ ∧ p 0 = -x ↔ ∃ i : Fin (P.left j), p = rail (-x) (B.atY j i)
      constructor
      · rintro ⟨(⟨q,hq,rfl⟩|hp),e⟩
        · change -(q 0) = -x at e
          obtain ⟨i,rfl⟩ := (B.end_bend j hx hi).mp ⟨hq,neg_inj.mp e⟩
          exact ⟨i,mirror_rail _ _⟩
        linarith [B.flat_side hp,B.size]
      rintro ⟨i,rfl⟩
      have a := (B.end_bend (n := P.left j) j hx hi).mpr ⟨i,rfl⟩
      exact ⟨.inl ⟨_,a.1,mirror_rail _ _⟩,rfl⟩
    change _ ∧ p 0 = x ↔ ∃ i : Fin (P.right j), p = rail x (B.atY j i)
    rw [← B.end_bend j hx hi]
    refine ⟨?_,fun h => ⟨.inr h.1,h.2⟩⟩
    rintro ⟨(⟨q,hq,rfl⟩|hp),e⟩
    · change -(q 0) = x at e
      linarith [B.flat_side hq,B.size]
    exact ⟨hp,e⟩
  next no =>
    have eq : P.sizes b j = P.left j := by
      cases b; rfl; exact (P.matchOrd j (Bool.eq_false_iff.mpr no)).symm
    rw [eq]
    constructor
    · rintro ⟨hp,e⟩
      obtain ⟨i,y,_,_,z⟩ := mem_iUnion.mp hp
      refine ⟨i,?_⟩
      ext k; fin_cases k; exacts [e,y,z]
    rintro ⟨i,rfl⟩
    have a := abs_le.mp (show |signed b x| ≤ D by rw [abs_signed,abs_of_pos (B.size.trans hx)]; exact hi)
    exact ⟨mem_iUnion.mpr ⟨i,rfl,a.1,a.2,rfl⟩,rfl⟩

private lemma rail_warp (b : Bool) (h : 2*L R ≤ x) (j : Fin k) (i : Fin (P.sizes b j)) :
    B.warp (rail (signed b x) (B.atY j i)) = inlet D (signed b x)
      ((B.portAt P b).points ((enumeration (P.sizes b)).symm (toLex ⟨j,i⟩))) := by
  rw [Window.points,portAt,B.entry]
  ext k; fin_cases k
  · exact Warp.fixedX (t := signed b x) B.size (by rw [abs_signed]; exact h.trans (le_abs_self _)) _
  · rfl
  change Warp.up (L R) (B.roof (B.atY j i)) 0 = D+Slot.z R i-D
  rw [B.movesZero,atY,B.marked j (i.isLt.trans_le (P.cap b j)),add_sub_cancel_left]

theorem end_tracks (b : Bool) (h : 2*L R ≤ x) (hi : x ≤ D) :
    B.warp '' B.skeleton P ∩ {q | q 0 = signed b x} =
      range (fun i => inlet D (signed b x) ((B.portAt P b).points i)) := by
  have test (q : Space) : B.warp q 0 = signed b x ↔ q 0 = signed b x := by
    have e := (B.monotoneX (q 1)).injective.eq_iff (a := q 0) (b := signed b x)
    rw [Warp.fixedX (t := signed b x) B.size (by rw [abs_signed]; exact h.trans (le_abs_self _))] at e
    exact e
  ext q
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,e⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    obtain ⟨i,rfl⟩ := (B.end_flat P j b h hi).mp ⟨hj,(test p).mp e⟩
    exact ⟨_,(B.rail_warp P b h j i).symm⟩
  rintro ⟨i,rfl⟩
  obtain ⟨⟨j,i⟩,rfl⟩ := (enumeration (P.sizes b)).symm.surjective i
  have a := (B.end_flat P j b h hi).mpr ⟨i,rfl⟩
  exact ⟨⟨_,mem_iUnion.mpr ⟨j,a.1⟩,B.rail_warp P b h j i⟩,rfl⟩

#print axioms end_tracks

end Rack
end Diao
end
