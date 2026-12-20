module

public import Diao.Cap
public import Diao.Scaffold

/-!
Only data in the source diagram enter `PaperCuts`. In particular there
is no length, box size, thickness or asymptotic constant to choose. One
crossing may be peeled off with four transverse hits. In the absence
of crossings one can join two windows, or separate two nonempty lists
of chords on a single window, with no transverse hits.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao

open Surgery (Sphere)

structure Drawing (D : Diagram) where
  Piece : Type
  root : Piece
  size : Piece → Counts
  initial : size root = ⟨D.n,0,0⟩
  U : Piece → Set Sphere
  whole : U root = univ
  tape : Piece → Tape
  lift : Space → ℝ
  continuous : ContinuousOn lift D.knot
  over : D.KeepsOver lift

namespace Drawing

variable {D : Diagram} (A : Drawing D)

def cut (p l k : A.Piece) :=
  let f := triple p l k
  Disjoint (A.U l) (A.U k) ∧
  (∀ g, (A.size (f g)).windows ≤ (A.size p).windows+1) ∧
  ∀ R : ℕ, 0 < R → (∀ g, (A.size (f g)).ends ≤ R*R) →
    ∃ s : Score (fun g => (A.size (f g)).windows) R,
      Nonempty (s.Flat D A.lift (A.U ∘ f) (A.tape ∘ f))

def disk (p : A.Piece) := (A.size p).windows = 1 ∧
  Nonempty (Bowl.Disk D A.lift (A.U p) (A.tape p))

def isolate (p : A.Piece) :=
  ∃ l k, A.cut p l k ∧ A.disk l ∧ (A.size l).ends = 4 ∧
    (A.size k).crossings + 1 = (A.size p).crossings ∧ (A.size k).ends = (A.size p).ends + 4

def separate (p : A.Piece) :=
  ∃ l k, A.cut p l k ∧ (A.size l).crossings = 0 ∧ (A.size k).crossings = 0 ∧
    (A.size l).ends + (A.size k).ends = (A.size p).ends ∧
    ((A.size l).windows = 1 ∧ 0 < (A.size k).windows ∧ (A.size k).windows + 1 = (A.size p).windows ∨
      (A.size l).windows = 1 ∧ (A.size k).windows = 1 ∧ (A.size p).windows = 1 ∧
      0 < (A.size l).ends ∧ 0 < (A.size k).ends)

def Shave := ∀ p, A.disk p ∨ A.isolate p ∨ A.separate p

def theater : Theater D where
  Piece := A.Piece
  root := A.root
  size := A.size
  initial := A.initial
  src p := D.upper ⁻¹' A.U p
  whole := by rw [A.whole,preimage_univ]
  lift := A.lift
  continuous := A.continuous
  over := A.over
  roster p := (A.tape p).thicken D

theorem casts {p l k} (h : A.cut p l k) : A.theater.cut p l k := by
  obtain ⟨dis,more,make⟩ := h
  refine ⟨dis.preimage _,more,?_⟩
  intro R hr ok
  obtain ⟨s,⟨flat⟩⟩ := make R hr ok
  exact ⟨s,flat.fills⟩

theorem separator (h : HasScaffolds A.size A.cut) : Separator A.theater.size A.theater.cut := by
  intro p m hm size
  obtain ⟨l,k,x,y,ok,rest⟩ := h.separator p m hm size
  exact ⟨l,k,x,y,A.casts ok,rest⟩

theorem peels {d δ : ℝ} (h : A.Shave)
    (base : ∀ p, A.disk p → A.theater.base d δ p) : A.theater.Peels d δ := by
  intro p
  rcases h p with done|⟨l,k,c,leaf,four,one,ends⟩|⟨l,k,c,v,w,ends,kind⟩
  · exact .inl (base p done)
  · refine .inr ⟨l,k,A.casts c,⟨?_,.inl (base l leaf)⟩,?_,.inr ?_⟩
    · change (A.size l).ends ≤ (A.size p).ends + 4; omega
    · exact ends.le
    have win : (A.size k).windows ≤ (A.size p).windows + 1 := c.2.1 (some true)
    change (A.size k).fuel < (A.size p).fuel
    unfold Counts.fuel; omega
  refine .inr ⟨l,k,A.casts c,⟨?_,.inr ?_⟩,?_,.inr ?_⟩
  all_goals simp only [theater,Counts.fuel]; omega

end Drawing

def PaperCuts := ∀ D : Diagram, 0 < D.n →
  ∃ A : Drawing D, HasScaffolds A.size A.cut ∧ A.Shave

theorem PaperCuts.theaters (h : PaperCuts) :
    ∃ d ≥ (1:ℝ), ∃ δ ∈ Ioc (0:ℝ) (1/130), ∀ D : Diagram, 0 < D.n →
    ∃ S : Theater D, Separator S.size S.cut ∧ S.Peels d δ := by
  obtain ⟨d,hd,δ,hδ,base⟩ := Bowl.supply
  refine ⟨d,hd,δ,hδ,?_⟩
  intro D hn
  obtain ⟨A,mesh,shave⟩ := h D hn
  refine ⟨A.theater,A.separator mesh,A.peels shave ?_⟩
  rintro p ⟨one,⟨a⟩⟩
  refine ⟨one.le,?_⟩
  simp only [Theater.atPlane,Theater.strands,Drawing.theater,one]
  exact base a

#print axioms Drawing.casts
#print axioms Drawing.peels
#print axioms PaperCuts.theaters

end Diao
end
