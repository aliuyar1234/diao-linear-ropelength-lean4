module

public import Diao.Thin

/-! Open a split window by a rectangle crossing the zero section.
Every marked spoke meets one vertical side in exactly one point. -/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao
open Diagram (Grid)
open Surgery (Sphere)
open Paint.Radial (Aperture Single)
open Paint.Radial renaming point → beam

namespace Signals
variable {q : ℕ} {J : Type} {P : Signals q J} {d r : ℝ} {j : J} {f : Grid → Sphere}

lemma Slim.cell (a : P.Slim d r) (j : J) : Paint.ClosedCell (P.box d r j) :=
  .of_convex (compact_box _) ((convex_Icc _ _).prod (convex_Icc _ _))
    ⟨(0,P.mid (.inr j)),(inner_box _ _).mpr (by simpa using And.intro a.pos a.width)⟩

lemma Slim.aperture (a : P.Slim d r) {k : ℂ → Sphere} (c : Continuous f)
    (i : InjOn f (P.box d r j)) (m : MapsTo f (P.box d r j) (k '' ball 0 1))
    (e : f (0,P.mid (.inr j)) = k 0) : Aperture k 1 (f '' P.box d r j) := by
  obtain ⟨s,t⟩ := Paint.inside (compact_box j) c.continuousOn i
  have shape := a.cell j
  refine ⟨(shape.compact.image c).isClosed,?_,?_,image_subset_iff.mpr m,?_⟩
  · rw [← s]; exact shape.connected.image f c.continuousOn
  · rw [← t]; exact shape.jordan.image c.continuousOn (i.mono shape.compact.isClosed.frontier_subset)
  rw [← s,← e]
  exact ⟨_,(inner_box j _).mpr (by simpa using And.intro a.pos a.width),rfl⟩

end Signals

namespace Material.Caps.Route
variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p} {q : ℕ} (R : C.Route q)
  {d r : ℝ}

def Near (j : R.Fork) (z : Grid) := R.E.line z ∈ C.k j '' ball 0 1 ∧ ∀ i, post p i = j.val →
  (R.E.line z ∈ C.spoke i ↔ 0 < signed (R.pass i) z.1 ∧ z.2 = R.seat j+R.velocityAt j i*z.1)

lemma near (j : R.Fork) : ∀ᶠ z in 𝓝 ((0,R.data.mid (.inr j)) : Grid), R.Near j z :=
  (R.E.cont.continuousAt.eventually (((C.emb _).isOpenMap _ isOpen_ball).eventually_mem
    ((R.anchor j).symm ▸ C.centre j))).and (R.velocity j).choose_spec.1

def slot (d r : ℝ) (j : R.Fork) := R.E.line '' R.data.box d r j

variable {R} {j : R.Fork}

lemma slot_fit (h : R.data.Slim d r) (a : ∀ z ∈ R.data.box d r j, R.Near j z) :
    Aperture (C.k j) 1 (R.slot d r j) ∧ ∀ z ∈ C.dots j, Single (C.k j) (R.slot d r j) z := by
  have inj : InjOn R.E.line (R.data.box d r j) := fun _ x _ y => R.E.line_inj (h.fits x) (h.fits y)
  have fit := h.aperture R.E.cont inj (k := C.k j) (fun _ m => (a _ m).1) (R.anchor j)
  refine ⟨fit,?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := C.dots_iff.mp hz
  let x := signed (R.pass i) r
  have unique (s : ℝ) (hs : 0 < s ∧ beam (C.k j) s (C.way i) ∈ frontier (R.slot d r j)) :
      beam (C.k j) s (C.way i) = R.E.line (x,R.seat j + R.velocityAt j i*x) := by
    have n := (C.emb j).injective.mem_set_image.mp (fit.small (fit.closed.frontier_subset hs.2))
    rw [mem_ball_zero_iff,Paint.Radial.radial hs.1.le] at n
    have spoke : beam (C.k j) s (C.way i) ∈ C.spoke i :=
      spoke_iff.mpr ⟨_,⟨hs.1,n⟩,by rw [hi]⟩
    obtain ⟨w,m,eq⟩ := (Paint.inside (Signals.compact_box j) R.E.cont.continuousOn inj).2.symm.subset hs.2
    have b := (Signals.compact_box _).isClosed.frontier_subset m
    obtain ⟨pos,line⟩ := ((a w b).2 i hi).mp (eq.symm ▸ spoke)
    have lt := h.tilt (.inr j) (R.pass i) _ (show R.velocityAt j i ∈ _ from ⟨i,⟨hi,rfl⟩,rfl⟩)
      w.1 (by linarith [h.pos,((Signals.in_box j w).mp b).1])
    have edge : |w.1| = r := ((Signals.in_box j w).mp b).1.eq_or_lt.resolve_right fun l =>
      m.2 ((Signals.inner_box _ _).mpr ⟨l,by rw [line]; simpa [data,coord] using lt⟩)
    have u : w.1 = x := by
      cases v : R.pass i <;> simp [v,x,signed] at pos ⊢
      · rw [abs_of_neg pos] at edge; linarith
      rwa [abs_of_pos pos] at edge
    exact eq.symm.trans (congrArg _ (Prod.ext u (by rw [line,u])))
  exact fun s m t n => (Paint.Radial.eq (C.emb _) m.1 n.1 ((unique s m).trans (unique t n).symm)).1

#print axioms slot_fit

end Material.Caps.Route
end Diao
end
