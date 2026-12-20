module

public import Diao.Blank
public import Diao.Peel

/-!
There is one bound and one secant scale for *all* primitive disks. No
finiteness of their charts, or of their possible parent cuts, is assumed.
-/

@[expose] public section

open Function
open Set hiding center
open scoped InnerProductSpace

noncomputable section
namespace Diao.Bowl

open Rack
open Surgery (Sphere)

def plate (r : Roster) : Boundary where
  normal := ex
  level := 0
  pair x y := ∃ z, r 0 x z ∧ y = !₂[0,(emboss z).1,(emboss z).2]

def orient (i : Bool) (q : Roll) : Motion :=
  q.move.trans (if i then mirrorZ else reflectX)

lemma reflect (i q) (p : Space) : signed i (orient i q p 0) = p 0 := by
  cases i
  · change signed false (mirrorX false (q.move p) 0) = _
    rw [mirrorX_apply,← q.x p]; exact signed_twice _ _
  change mirrorZ (q.move p) 0 = _
  rw [mirrorZ_apply]
  exact q.x p

lemma landing (i q) (p : Point) :
    orient i q !₂[0,p.1,p.2] = dock (cube 0) (some i) (q.flat p) := by
  change (if i then mirrorZ else reflectX) (q.move !₂[0,p.1,p.2]) = _
  rw [q.in_space]
  cases i
  · rw [ite_eq_right (by decide)]
    change mirrorX false _ = _
    simp [mirrorX_apply,dock,cube,signed]
  simp [mirrorZ_apply,dock,cube,signed]

theorem requested (r i q) : (plate r).move (orient i (q 0)) =
    (rowOf r 1 0 q).front (cube 0) i := by
  apply Boundary.compare
  · intro x
    obtain ⟨y,rfl⟩ := (orient i (q 0)).surjective x
    rw [Boundary.offset]
    change ⟪ex,y⟫_ℝ - 0 = ⟪bearing (some i),orient i (q 0) y⟫_ℝ - (0:ℝ)/2
    rw [inner_ex,bearing_side,reflect,zero_div]
  intro x y
  change (∃ z, r 0 x z ∧ (orient i (q 0)).symm y = !₂[0,(emboss z).1,(emboss z).2]) ↔ _
  simp only [AffineIsometryEquiv.symm_apply_eq,landing]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,⟨0,by exact Nat.zero_lt_one,_,⟨z,hz,rfl⟩,by simp [Lineup.spot,rowOf]⟩,rfl⟩
  rintro ⟨_,⟨j,hj,_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
  obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  exact ⟨z,hz,by simp [Lineup.spot,rowOf,show ((0,0) : Point) = 0 from rfl]⟩

lemma behind {X : Tile} {d : ℝ}
    (bound : ∀ p ∈ X.target, p 0 ∈ Icc (-d) 0 ∧ |p 1| ≤ d ∧ |p 2| ≤ d) (i q) :
    (X.move (orient i q)).Behind i d := by
  intro y hy
  rw [Tile.move_target] at hy
  obtain ⟨p,hp,rfl⟩ := hy
  obtain ⟨ax,b,c⟩ := bound p hp
  rw [reflect]
  refine ⟨ax,?_⟩
  have k : |q.move p 1| ≤ d ∧ |q.move p 2| ≤ d := by
    rw [q.point]; split <;> simp [abs_signed,b,c]
  cases i
  · change |mirrorX false (q.move p) 1| ≤ d ∧ |mirrorX false (q.move p) 2| ≤ d
    rw [mirrorX_apply]; exact k
  simp [orient,mirrorZ_apply,k.1,k.2]

variable {D : Diagram} {v : Space → ℝ} {U : Set Sphere} {r : Tape} {δ : ℝ}

theorem Disk.shows (a : Disk D v U r) {X : Tile} (src : X.src = D.upper ⁻¹' U)
    (map : ∀ x z, D.pin x = a.cast z → X.f x = mold z)
    (trace : X.trace (D.resolution v) = paths a.σ) (small : δ ≤ 1/130) :
    X.Shows (D.resolution v) δ (plate (r.thicken D)) := by
  have at_rim (j : Label a.count) (u : Depth) : mold ((j,rim),u) =
      !₂[0,(emboss ⟨a.count,j,u⟩).1,(emboss ⟨a.count,j,u⟩).2] := by
    rw [mold,collar (by norm_num [rim])]; simp [rim,emboss]
  have eq (x y) : (plate (r.thicken D)).pair x y ↔ x ∈ X.src ∧ X.f x = y ∧ y 0 = 0 := by
    simp only [plate,a.labelled]
    constructor
    · rintro ⟨_,⟨j,e,rfl⟩,rfl⟩
      exact ⟨src.symm.subset (a.full.subset ⟨_,e.symm⟩),
        (map x ((j,rim),(D.pin x).2) (Prod.ext e rfl)).trans (at_rim _ _),rfl⟩
    rintro ⟨hx,rfl,k⟩
    obtain ⟨⟨j,t⟩,e⟩ := a.full.symm.subset (src.subset hx)
    let u := (D.pin x).2
    have f := map x ((j,t),u) (Prod.ext e.symm rfl)
    rw [f] at k
    change axis t u = 0 at k
    have le := front_only (show -1 < axis t u by rw [k]; norm_num)
    rw [axis_front (by linarith)] at k
    obtain rfl : t = rim := Subtype.ext (sub_eq_zero.mp k)
    exact ⟨_,⟨j,e.symm,rfl⟩,f.trans (at_rim j u)⟩
  constructor
  · intro x y; rw [eq]; simp [plate,inner_ex]
  rw [trace]
  intro y hy near
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hy
  simp only [plate,inner_ex] at near
  have h := front_only (show -1 < axis t (taper (a.σ i) t) from
    lt_trans (by linarith) near)
  have m : strand i (a.σ i) rim ∈ X.trace (D.resolution v) := by
    rw [trace]; exact mem_iUnion.mpr ⟨i,rim,rfl⟩
  obtain ⟨x,⟨hx,hc⟩,e⟩ := m
  refine ⟨x,hc,_,(eq _ _).mpr ⟨hx,e,?_⟩,?_⟩
  · change axis rim _ = 0; rw [axis_front (by norm_num [rim])]; norm_num [rim]
  change strand i (a.σ i) t ∈ LineThrough (strand i (a.σ i) rim) ex
  simp only [strand]
  rw [collar h.le,collar (by norm_num [rim]),taper_end _ h.le,
    taper_end _ (by norm_num [rim])]
  exact parallel_x rfl rfl

theorem supply : ∃ d ≥ (1:ℝ), ∃ δ ∈ Ioc (0:ℝ) (1/130),
    ∀ {D : Diagram} {v : Space → ℝ} {U : Set Sphere} {r : Tape}, Disk D v U r →
    ∀ i (q : Pose), ∃ X : Tile, X.src = D.upper ⁻¹' U ∧ X.RigidSpot ∧ X.Behind i d ∧
      Secants (X.trace (D.resolution v)) δ δ ∧
      X.Shows (D.resolution v) δ ((rowOf (r.thicken D) 1 0 q).front (cube 0) i) := by
  choose b hb box using bounded
  obtain ⟨d,hd⟩ := (finite_range (fun i : Fin 5 => b i)).bddAbove
  have big (m : ℕ) (hm : m ≤ 4) : b m ≤ d := hd ⟨⟨m,Nat.lt_succ_of_le hm⟩,rfl⟩
  obtain ⟨δ,hδ,good⟩ := common
  refine ⟨d,(hb 0).trans (big 0 (by decide)),δ,hδ,?_⟩
  intro D v U r a i q
  obtain ⟨a,spot⟩ := a.blank
  obtain ⟨X,src,map,part,trace⟩ := a.tile
  let M := orient i (q 0)
  refine ⟨X.move M,src,(a.rigid spot src map).move M,behind ?_ _ _,?_,?_⟩
  · intro p hp
    obtain ⟨z,rfl⟩ := part hp
    obtain ⟨⟨lo,hi⟩,y,k⟩ := box _ z
    exact ⟨⟨(neg_le_neg (big _ a.small)).trans lo,hi⟩,y.trans (big _ a.small),k.trans (big _ a.small)⟩
  · rw [Tile.move_trace,trace]; exact good _ a.small a.σ a.pair M
  rw [← requested]; exact (a.shows src map trace hδ.2).move M

#print axioms requested
#print axioms Disk.shows
#print axioms supply

end Diao.Bowl
end
