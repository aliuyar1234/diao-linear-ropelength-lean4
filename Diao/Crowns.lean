module

public import Diao.RimMarks

/-!
Identify all tracks at the raised sockets, including through changes of
direction and with zero occupation on either or both of the two sides.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Rack

variable {R k n : ℕ} {D z : ℝ} {p : Space} (B : Rack R k D) (P : Ledger R k)

private theorem high_bends (j : Fin k) (h : n ≤ R*R) (lo : L R ≤ z) (hi : z ≤ 100*L R) :
    p ∈ B.warp '' B.bends j n ∧ p 2 = z ↔
    ∃ i : Fin n, p = outlet (B.site j) z (L R+Slot.z R i,Slot.x R i) := by
  rw [bends,image_iUnion,mem_iUnion,← exists_and_right]
  apply exists_congr
  intro i
  have mark : B.roof (B.atY j i) = Slot.z R i := B.marked j (i.isLt.trans_le h)
  have small := (B.small (B.atY j i)).2
  rw [mark] at small
  rw [B.elbow_image,mark]
  constructor
  · rintro ⟨⟨y,_,_,u⟩,e⟩
    have x := (u.resolve_right (fun a => by linarith [a.1,B.size])).1
    ext i; fin_cases i; exacts [x,y,e]
  rintro rfl
  exact ⟨⟨rfl,by change L R + Slot.z R i ≤ D; linarith [B.room,B.size],hi,
    .inl ⟨rfl,by change Slot.z R i ≤ z; linarith [B.size]⟩⟩,rfl⟩

private lemma top_flat (j : Fin k) (hj : P.split j = true) (lo : L R ≤ z) (hi : z ≤ 100*L R) :
    p ∈ B.warp '' B.flat P j ∧ p 2 = z ↔
      p ∈ range (fun i => outlet (B.site j) z ((B.crown P j).points i)) := by
  obtain ⟨right,left⟩ := Window.top B.positive (P.capR j) (P.capL j)
  change ∀ i : Fin (P.right j), (B.crown P j).points (i.rev.castAdd (P.left j)) = _ at right
  change ∀ i : Fin (P.left j), (B.crown P j).points (i.natAdd (P.right j)) = _ at left
  have flip (u y : ℝ) : reflectX (outlet (B.site j) z (u,y)) = outlet (B.site j) z (-u,y) := by
    ext i; fin_cases i <;> rfl
  rw [flat,ite_eq_left hj,image_union,image_comm B.mirror]
  constructor
  · rintro ⟨(⟨q,hq,rfl⟩|hp),e⟩
    · obtain ⟨i,rfl⟩ := (B.high_bends (p := q) j (P.capL j) lo hi).mp ⟨hq,e⟩
      exact ⟨_,(congrArg (outlet (B.site j) z) (left i)).trans (flip _ _).symm⟩
    obtain ⟨i,rfl⟩ := (B.high_bends j (P.capR j) lo hi).mp ⟨hp,e⟩
    exact ⟨_,congrArg (outlet (B.site j) z) (right i)⟩
  rintro ⟨i,rfl⟩
  dsimp only
  induction i using Fin.addCases with
  | left i =>
    have w := right i.rev
    rw [Fin.rev_rev] at w
    rw [w]
    have h := (B.high_bends j (P.capR j) lo hi).mpr ⟨i.rev,rfl⟩
    exact ⟨.inr h.1,h.2⟩
  | right i =>
    rw [left i]
    have h := (B.high_bends j (P.capL j) lo hi).mpr ⟨i,rfl⟩
    exact ⟨.inl ⟨_,h.1,flip _ _⟩,rfl⟩

theorem top_tracks (j : Fin k) (hj : P.split j = true) (lo : L R ≤ z) (hi : z ≤ 100*L R) :
    B.warp '' B.skeleton P ∩ {q | q 2 = z ∧ |q 1-B.site j| ≤ 3*L R} =
      range (fun i => outlet (B.site j) z ((B.crown P j).points i)) := by
  ext p
  rw [← B.top_flat P j hj lo hi]
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,e,near⟩
    obtain ⟨l,hl⟩ := mem_iUnion.mp hq
    have eq : l = j := by
      by_contra ne
      have t := abs_sub_le (B.site l) (q 1) (B.site j)
      rw [abs_sub_comm (B.site l) (q 1)] at t
      change |q 1-B.site j| ≤ 3*L R at near
      linarith only [t,near,B.strip P l hl,B.far ne,B.size]
    exact ⟨⟨_,eq ▸ hl,rfl⟩,e⟩
  rintro ⟨⟨q,hq,rfl⟩,e⟩
  exact ⟨⟨_,mem_iUnion.mpr ⟨j,hq⟩,rfl⟩,e,(B.strip P j hq).le.trans (by linarith [B.size])⟩

#print axioms top_tracks

end Diao.Rack
end
