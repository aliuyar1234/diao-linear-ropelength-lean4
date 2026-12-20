module

public import Diao.Shell

/-!
The actual intersections of the embedded connector with the attaching
planes. These are equalities, at every transverse depth. In particular
neither a missing patch in the unmarked part nor a second sheet over a
marked point would pass these tests.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Rack

variable {R k n : ℕ} {D x : ℝ} (B : Rack R k D) (P : Ledger R k)

theorem end_section (u : Depth) (hx : 2*L R ≤ |x|) (hd : |x| ≤ D) :
    B.relief P u ∩ {p | p 0 = x} = inlet D x '' B.endFace.sectionAt u := by
  have test (p : Space) : B.warp p 0 = x ↔ p 0 = x := by
    have t := (B.monotoneX (p 1)).injective.eq_iff (a := p 0) (b := x)
    rw [Warp.fixedX B.size hx] at t
    exact t
  have hu := B.thin u
  have flat : |(u:ℝ)| ≤ D/4 := by linarith [B.room,B.size]
  ext q
  rw [Face.sectionAt,image_image]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,eq⟩
    have e := (test p).mp eq
    have a : floorDist D p = D+u := by
      rcases hp with h|⟨_,_,i,_,f⟩
      · exact h.2.1
      have b := B.x_le i p
      rw [e] at b
      linarith [(abs_le.mp hu).2,B.size]
    obtain ⟨s,hs,es⟩ := (Square.frame B.endFace.pos flat (p 1,p 2+D)).mp a
    refine ⟨s,hs,?_⟩
    dsimp only
    rw [← B.end_warp hs hu hx,es]
    congr 1
    ext i; fin_cases i
    exacts [e.symm,rfl,add_sub_cancel_right _ _]
  rintro ⟨s,hs,rfl⟩
  dsimp only
  rw [← B.end_warp hs hu hx]
  let p := inlet D x (Square.place D s u)
  refine ⟨⟨p,.inl ⟨hd,?_,?_⟩,rfl⟩,(test _).mpr rfl⟩
  · change ‖((Square.place D s u).1,(Square.place D s u).2-D+D)‖ = D+u
    rw [sub_add_cancel]; exact Square.radius B.endFace.pos flat s
  intro _ j _
  exact le_trans (by change _ ≤ |x|; linarith [B.size,(abs_le.mp hu).2]) (B.x_le j p)

def roofPlane (R : ℕ) := {p : Space | p 2 = 100*L R}
def topZone (j : Fin k) := {p : Space | |p 1-B.site j| ≤ 2*L R}

theorem top_section (u : Depth) (j : Fin k) (hj : P.split j = true) :
    B.relief P u ∩ (roofPlane R ∩ B.topZone j) =
      outlet (B.site j) (100*L R) '' (Window.opposite B.positive).sectionAt u := by
  have test (p : Space) : B.warp p 2 = 100*L R ↔ p 2 = 100*L R := by
    have t := (B.monotoneZ (p 1)).injective.eq_iff (a := p 2) (b := 100*L R)
    rw [B.staysH] at t
    exact t
  have hu := B.thin u
  have small : |(u:ℝ)| ≤ L R/4 := by linarith [B.size]
  ext q
  rw [Face.sectionAt,image_image]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,eq,near⟩
    have e := (test p).mp eq
    have at_j : B.footDist j p = L R+u := by
      rcases hp with h|⟨_,_,i,_,f⟩
      · linarith [z_le D p,h.2.1,B.size,(abs_le.mp hu).2]
      have d : i = j := by
        by_contra ne
        have gap := abs_sub_le (B.site i) (p 1) (B.site j)
        rw [abs_sub_comm (B.site i) (p 1)] at gap
        change |p 1-B.site j| ≤ 2*L R at near
        linarith only [B.far ne,gap,B.y_le i p,B.size,f,near,(abs_le.mp hu).2]
      exact d ▸ f
    obtain ⟨s,hs,es⟩ := (Square.frame B.size small (p 0,p 1-B.site j)).mp at_j
    refine ⟨s,hs,?_⟩
    dsimp only
    rw [← B.top_warp j hs hu,es]
    congr 1
    ext i; fin_cases i
    exacts [rfl,add_sub_cancel _ _,e.symm]
  rintro ⟨s,hs,rfl⟩
  dsimp only
  rw [← B.top_warp j hs hu]
  let p := outlet (B.site j) (100*L R) (Square.place (L R) s u)
  have eq : B.footDist j p = L R+u := by
    change ‖((Square.place (L R) s u).1,B.site j+(Square.place (L R) s u).2-B.site j)‖ = L R+u
    rw [add_sub_cancel_left]; exact Square.radius B.size small s
  have h : (u:ℝ) ≤ 100*L R := by linarith [B.size,(abs_le.mp hu).2]
  exact ⟨⟨p,.inr ⟨h,le_rfl,j,hj,eq⟩,rfl⟩,(test _).mpr rfl,
    (B.y_le j p).trans (by linarith [(abs_le.mp hu).2,B.size])⟩

theorem exits (u : Depth) : B.relief P u ∩ roofPlane R =
    ⋃ j, ⋃ _ : P.split j = true, outlet (B.site j) (100*L R) ''
      (Window.opposite B.positive).sectionAt u := by
  apply subset_antisymm
  · rintro p ⟨h,e⟩
    obtain ⟨q,hq,rfl⟩ := h
    have t := (B.monotoneZ (q 1)).injective.eq_iff (a := q 2) (b := 100*L R)
    rw [B.staysH] at t
    have hi := t.mp e
    rcases hq with h|⟨a,b,j,hj,f⟩
    · linarith [z_le D q,h.2.1,B.scale.1,u.property.2]
    refine mem_iUnion₂.mpr ⟨j,hj,?_⟩
    rw [← B.top_section P u j hj]
    exact ⟨⟨q,.inr ⟨a,b,j,hj,f⟩,rfl⟩,e,(B.y_le j q).trans (by linarith [B.scale.1,u.property.2])⟩
  apply iUnion₂_subset
  intro j hj
  rw [← B.top_section P u j hj]
  exact inter_subset_inter_right _ inter_subset_left

#print axioms end_section
#print axioms top_section
#print axioms exits

end Diao.Rack
end
