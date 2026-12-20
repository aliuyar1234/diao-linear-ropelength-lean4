module

public import Diao.Deck

/-!
Route between the roof and three prescribed rows. For the intermediate
levels of each transfer we may use the target ordinates themselves:
they are already separated, and fit in the narrow upward corridor.
-/

@[expose] public section

open Set hiding center
open Topology Function

noncomputable section
namespace Diao

open Rack Gate Stand

variable {D w G : ℝ} {I X J : Type} [TopologicalSpace X]

def bankLength (D w G : ℝ) : Gate → ℝ
  | none => 50*D-110*w
  | some _ => G-11*D

def Orderly (g : I → Gate) (w : ℝ) (y : I → ℝ) :=
  ∀ i j, g i = g j → i ≠ j → 20*w ≤ |y i - y j|

structure Stocked (S : Stand D w I X) : Prop where
  large : 1000 ≤ w
  wide : 1000*w ≤ D
  first : ∀ i, |(S.port i).site.1| ≤ 5*D
  second : ∀ i, |(S.port i).site.2| ≤ if (S.port i).g = none then D/8 else 5*D
  steps : Orderly (fun i => (S.port i).g) w (fun i => (S.port i).site.1)

theorem Orderly.pitch {S : Stand D w I X} {y : I → ℝ}
    (h : Orderly (fun i => (S.port i).g) w y) (g) : Pitch w (fun i : S.Group g => y i) :=
  fun i j ne => h _ _ (i.property.trans j.property.symm) (fun e => ne (Subtype.ext e))

def Stocked.dispatch {S : Stand D w I X} (h : Stocked S) (high : 1000*D ≤ G)
    (y : I → ℝ) (bound : ∀ i, |y i| ≤ D/8) (sep : Orderly (fun i => (S.port i).g) w y) :
    Schedule S where
  target i := (y i,0)
  level := y
  span := bankLength D w G
  length g := by cases g <;> simp only [bankLength] <;> linarith [h.wide,h.large]
  large := h.large
  wide := h.wide
  room g := by
    have a : 1 ≤ D := by linarith [h.wide,h.large]
    have b : D/8 ≤ if g = none then D/8 else 5*D := by split <;> linarith
    refine ⟨a,le_rfl,by split <;> linarith,?_,?_,fun i => (bound i).trans b,
      h.steps.pitch g,sep.pitch g,.inl (sep.pitch g)⟩
    · exact fun i => ⟨h.first i,by simpa only [i.property] using h.second i⟩
    exact fun i => ⟨(bound i).trans (by linarith),le_trans (by rw [abs_zero]; linarith) b⟩

variable {R k : ℕ} {B : Rack R k D} {P : Ledger R k} {V : ∀ a, Window (P.count a)}

namespace Fan

variable (T : Fan B P V) (size : ∀ a, (V a).S ≤ L R) (p : J → Bypass D (L R))
  (step : Pitch (L R) (fun j => (p j).y))

abbrev Index (P : Ledger R k) (J : Type) := P.Socket ⊕ J × Bool

def sideOf (P : Ledger R k) (p : J → Bypass D (L R)) : Index P J → Gate :=
  Sum.elim (door P) (fun q => if q.2 then none else some (p q.1).b)

def source (B : Rack R k D) (P : Ledger R k) (p : J → Bypass D (L R)) : Index P J → ℝ × ℝ :=
  Sum.elim (B.basepoint P) (fun q => ((p q.1).y,0))

private theorem mixed (a : P.Socket) (i : J) : 20*L R ≤ |(B.basepoint P a).1-(p i).y| := by
  rw [abs_sub_comm]
  refine le_trans ?_ (abs_sub_abs_le_abs_sub _ _)
  have h : |(B.basepoint P a).1| ≤ D/8 := by
    cases a with
    | inl b => change |(0:ℝ)| ≤ D/8; rw [abs_zero]; linarith [B.scale]
    | inr j => exact B.width _
  linarith [B.scale,(p i).site.1]

include step in
theorem orderly (B : Rack R k D) (P : Ledger R k) :
    Orderly (sideOf P p) (L R) (fun i => (source B P p i).1) := by
  rintro (a|⟨i,b⟩) (c|⟨j,d⟩) eq ne
  · rcases a with a|a <;> rcases c with c|c
    · exact (ne (congrArg _ (congrArg _ (Option.some.inj eq)))).elim
    · cases (show some a = none from eq)
    · cases (show none = some c from eq)
    have diff : a.val ≠ c.val := fun e => ne (by rw [Subtype.ext e])
    exact le_trans (by linarith [B.scale.1]) (B.far diff)
  · exact mixed p a j
  · rw [abs_sub_comm]; exact mixed p c i
  apply step i j
  intro same
  subst j
  cases b <;> cases d <;> simp [sideOf] at eq ne

variable [Finite J]

def deck : Stand D (L R) (Index P J) (Deck (B.Hub P) p) := by
  have : CompactSpace (B.Hub P) := B.compact_hub P
  exact (T.stand size).together p (fun _ hx => (T.court_fit hx).1) step

lemma deck_gates : (fun i => ((T.deck size p step).port i).g) = sideOf P p := by
  funext i; cases i <;> rfl

theorem stocked : Stocked (T.deck size p step) := by
  have large := B.scale
  refine ⟨large.1,large.2,?_,?_,?_⟩
  · rintro ((b|j)|⟨i,b⟩)
    · change |(0:ℝ)| ≤ _; rw [abs_zero]; linarith
    · exact (B.width j).trans (by linarith)
    exact (p i).site.2.trans (by linarith)
  · rintro ((b|j)|⟨i,b⟩)
    · change |-D| ≤ 5*D; rw [abs_neg,abs_of_pos B.endFace.pos]; linarith
    · change |(0:ℝ)| ≤ D/8; rw [abs_zero]; linarith
    change |(0:ℝ)| ≤ if _ then _ else _
    rw [abs_zero]; split <;> linarith
  have eq : (fun i => ((T.deck size p step).port i).site.1) = (fun i => (source B P p i).1) := by
    funext i; cases i <;> rfl
  rw [T.deck_gates,eq]; exact orderly p step B P

def dispatch (high : 1000*D ≤ G) (y : Index P J → ℝ) (bound : ∀ i, |y i| ≤ D/8)
    (sep : Orderly (sideOf P p) (L R) y) : Schedule (T.deck size p step) :=
  (T.stocked size p step).dispatch high y bound (by rw [T.deck_gates]; exact sep)

/-- Simultaneous layout, including the two possibly empty lists of each
split interval, an arbitrary family of unsplit windows, and the transfers
to prescribed sites at x=±G and z=50D. -/
theorem assembled (high : 1000*D ≤ G) (y : Index P J → ℝ) (bound : ∀ i, |y i| ≤ D/8)
    (sep : Orderly (sideOf P p) (L R) y) :
    let S := T.deck size p step
    let A := T.dispatch size p step high y bound sep
    IsClosedEmbedding A.join.mount.sew ∧
      range A.join.mount.sew = range T.rig.sew ∪ (⋃ j, range (p j).paint) ∪ ⋃ g, range (A.bank g).ride ∧
      Pipes ((fun x => A.join.mount.sew (x,center)) '' Flanges.extend S.socket S.ink) := by
  have : CompactSpace (B.Hub P) := B.compact_hub P
  have : CompactSpace (Deck (B.Hub P) p) := Stand.compact p
  intro S A
  refine ⟨A.join.embedded,A.join.area.trans (congrArg (· ∪ ⋃ g, range (A.bank g).ride) ?_),
    A.join.controlled⟩
  ext z; constructor
  · rintro ⟨⟨x,u⟩,rfl⟩
    rcases x with x|⟨j,x⟩
    · exact .inl (mem_range_self (x,u))
    exact .inr (mem_iUnion.mpr ⟨j,mem_range_self (x,u)⟩)
  rintro (⟨⟨x,u⟩,rfl⟩|h)
  · exact ⟨(.inl x,u),rfl⟩
  obtain ⟨j,⟨x,u⟩,rfl⟩ := mem_iUnion.mp h
  exact ⟨(.inr ⟨j,x⟩,u),rfl⟩

end Fan

#print axioms Fan.stocked
#print axioms Fan.assembled

end Diao
end
