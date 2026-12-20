module

public import Diao.Stage

/-!
From the score of the cut to an actual casting in the dimensions of
the induction. The only quantifier over poses outside the proof is the
request at the parent. The two child requests are conclusions.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

def triple {A : Type} (p l r : A) : Gate → A
  | none => p
  | some false => l
  | some true => r

def faceOf (r : Roster) (n : Counts) (m : ℝ) (b : Box) (i : Bool) (p : Pose) :=
  (rowOf r n.windows (L (rows m)) p).front b i

namespace Score

variable {h : Gate → ℕ} {R : ℕ} {s : Score h R} {a d : Roll} {p : Pose}
  {f : Gate → Pose} {r : Gate → Roster} {C : Set Space} {U : Gate → Set Space}

theorem Marks.prints {F : s.Chart C} (marks : s.Marks F r (s.readings d p))
    (top : f none = p) (side : ∀ i, s.gate i ≠ none → f (s.gate i) (s.rank i) = s.ask a d p i)
    (w : Gate → ℝ) : (s.mounted d p).Prints F
      (fun g => rowOf (r g) (h g) (w g) (f g)) s.rank a d := by
  let S := s.mounted d p
  intro i x y
  change (∃ t, r (s.gate i) (s.rank i) x t ∧ y = (f (s.gate i) (s.rank i)).flat (emboss t)) ↔
    ∃ l u, F.labelAt x (S.last i l u) ∧ y = viewed a d (s.gate i) ((S.port i).panel.map (l,u))
  have hit (z) : F.labelAt x (S.last i (s.convert d p i z).1 (s.convert d p i z).2) ↔
      F.labelAt x (s.terminal i z) := iff_of_eq (congrArg (F.labelAt x) (s.terminal_eq d p i z))
  constructor
  · rintro ⟨t,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (marks _ _ _).mp hx
    exact ⟨_,_,(hit z).mpr hz,(s.in_frame a d p top side i z).symm⟩
  rintro ⟨l,u,hx,rfl⟩
  obtain ⟨z,e⟩ := (s.convert d p i).surjective (l,u)
  have h := hit z
  have eq := s.in_frame a d p top side i z
  rw [e] at h eq
  exact ⟨_,(marks _ _ _).mpr ⟨z,h.mp hx,rfl⟩,eq⟩

variable {m u v : ℝ} {b c : Box} {n : Gate → Counts}

theorem Fills.between {B₁ B₂ : Box} {G o t₁ t₂ : ℝ} (fill : s.Fills C U r)
    (more : ∀ g, h g ≤ h none+1) (bc : b.First c) (high : 1000*spanOf (h none) R ≤ G)
    (neg : t₁+B₁.x/2 = o-G) (pos : t₂-B₂.x/2 = o+G)
    (w : Gate → ℝ) (fit : ∀ t, L R/4 ≤ w t ∧ w t ≤ L R) (i : Bool) (p : Pose) :
    ∃ l k : Pose, Casting C (U none) (U (some false)) (U (some true))
      ((rowOf (r none) (h none) (w none) p).front b i)
      (((rowOf (r (some false)) (h (some false)) (w (some false)) l).front B₁ true).move (shift t₁))
      (((rowOf (r (some true)) (h (some true)) (w (some true)) k).front B₂ false).move (shift t₂))
      b c (spanOf (h none) R) G o := by
  obtain ⟨a,g,d,land⟩ := Roll.orient bc i
  obtain ⟨f,top,side⟩ := s.order.orient p (s.ask a d p)
  obtain ⟨F,all,both,marks⟩ := fill (s.readings d p) (s.directions d p)
  let _ := s.compact
  refine ⟨f (some false),f (some true),?_⟩
  rw [← top]
  refine (marks.prints top side w).cast (s.stocked d p) land high neg pos ?_ s.order all ?_ ?_
  · exact fun t => row_room _ _ _ _ (more t) (fit t).1 (fit t).2
  · rw [row_sources]; exact both false
  rw [row_sources]; exact both true

theorem Fills.cast {s : Score (fun g => (n g).windows) (rows m)} (fill : s.Fills C U r)
    (more : ∀ g, (n g).windows ≤ (n none).windows+1) (bc : b.First c)
    (su : Scale m u) (sv : Scale m v) (high : 1000*gap (n none) m ≤ trim m*c.x)
    (i : Bool) (p : Pose) :
    ∃ l k : Pose, Casting C (U none) (U (some false)) (U (some true))
      (faceOf (r none) (n none) m b i p)
      ((faceOf (r (some false)) (n (some false)) u (c.child m u v) true l).move (leftShift c m u v))
      ((faceOf (r (some true)) (n (some true)) v (c.child m v u) false k).move (rightShift c m u v))
      b c (gap (n none) m) (trim m*c.x) (offset c m u v) := by
  refine fill.between (B₁ := c.child m u v) (B₂ := c.child m v u) (o := offset c m u v)
    (t₁ := -(c.child m v u).x/2 - trim m*c.x) (t₂ := (c.child m u v).x/2 + trim m*c.x)
    more bc high (by unfold offset; ring) (by unfold offset; ring)
    (triple (L (rows m)) (L (rows u)) (L (rows v))) ?_ i p
  rintro (_|(_|_))
  · exact ⟨by change L (rows m)/4 ≤ L (rows m); unfold L; linarith [Nat.cast_nonneg (α := ℝ) (rows m)],
      le_rfl⟩
  · exact su.slot
  exact sv.slot

end Score

#print axioms Score.Marks.prints
#print axioms Score.Fills.between
#print axioms Score.Fills.cast

end Diao
end
