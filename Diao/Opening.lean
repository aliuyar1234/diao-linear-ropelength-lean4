module

public import Diao.Chords
public import Diao.Tracing

/-!
Open just the chosen Jordan curve. The small crossing cut need not be
part of a triangulation. Neither a metric estimate nor a balanced curve
is required of the opening operation.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao.Material

variable {D : Diagram} {g : D.Guard} {G : Set (Material g)}

structure Openings (G : Set (Material g)) : Prop where
  root : start g ∈ G
  along : ∀ p ∈ G, ∃ C : Caps p, ∀ (E : D.Edges p.ends) (A : Plot.Seam),
    A.Along (C.rods E) → ∃ l k : G, Opened p l.val k.val (C.toll E A) ∧
      l.val.size = C.cutSize E A false ∧ k.val.size = C.cutSize E A true
  around : ∀ p ∈ G, 0 < p.size.crossings →
    ∃ l k : G, Opened p l.val k.val 4 ∧ l.val.h = 1 ∧ l.val.Badge

variable (o : Openings G) (lift : g.Lift)

theorem Openings.separator (hn : 0 < D.n) :
    Separator (canvas o.root lift).theater.size (canvas o.root lift).theater.cut := by
  intro p m hm hs
  obtain ⟨C,build⟩ := o.along p.val p.property
  obtain ⟨E⟩ := p.val.edges hn
  obtain ⟨A,good⟩ := C.wall E
  obtain ⟨l,k,ok,left,right⟩ := build E A good.1
  have h := C.budget E A good hm hs
  have bal := good.2.1
  change p.val.size.weight ≤ m at hs
  refine ⟨l,k,_,_,(canvas o.root lift).casts (Opened.cut o.root lift ok),good.2.2.1.trans hs,
    by linarith only [bal false,hs],by linarith only [bal true,hs],?_,?_⟩
  · change Side p.val.size l.val.size m _; rw [left]; exact h false
  change Side p.val.size k.val.size m _; rw [right]; exact h true

theorem Openings.peels (hn : 0 < D.n) {d δ : ℝ}
    (base : ∀ p, (canvas o.root lift).disk p → (canvas o.root lift).theater.base d δ p) :
    (canvas o.root lift).theater.Peels d δ := by
  let B := canvas o.root lift
  intro p
  rcases Nat.eq_zero_or_pos p.val.size.crossings with none|has
  · have pos := p.val.windows_pos hn none
    obtain ⟨E⟩ := p.val.edges hn
    obtain ⟨C,build⟩ := o.along p.val p.property
    have split (A) (a : C.Free E A)
        (lower : (∀ b, (C.cutSize E A b).windows < p.val.h) ∨ p.val.h = 1 ∧
          ∀ b, (C.cutSize E A b).windows = 1 ∧ 0 < (C.cutSize E A b).ends) :
        ∃ l k, B.theater.cut p l k ∧ B.theater.less d δ p l ∧ B.theater.less d δ p k := by
      obtain ⟨along,no⟩ := C.free E a
      obtain ⟨l,k,ok,left,right⟩ := build E A along
      obtain ⟨v,n⟩ := ok.sums
      rw [no,left,right] at n
      rw [left,right] at v
      have same : p.val.size.windows = p.val.h := rfl
      refine ⟨l,k,B.casts (Opened.cut o.root lift ok),⟨?_,.inr ?_⟩,?_,.inr ?_⟩
      all_goals
        simp only [B,canvas,Drawing.theater,Counts.fuel,left,right]
        rcases lower with w|⟨_,w⟩ <;> have := w false <;> have := w true <;> omega
    rcases eq_or_lt_of_le (show 1 ≤ p.val.h from pos) with single|many
    · rcases le_or_gt p.val.size.ends 2 with few|several
      · exact .inl (base p ⟨single.symm,p.val.primitive hn lift single.symm none few⟩)
      obtain ⟨A,a,drop⟩ := C.chord E none single.symm several
      exact .inr (split A a (.inr ⟨single.symm,drop⟩))
    obtain ⟨A,a,drop⟩ := C.pair E none many
    exact .inr (split A a (.inl drop))
  obtain ⟨l,k,ok,one,badge⟩ := o.around p.val p.property has
  obtain ⟨v,n⟩ := ok.sums
  rw [badge.one] at v
  rw [badge.four] at n
  have c := Opened.cut o.root lift ok
  have win : k.val.size.windows ≤ p.val.size.windows + 1 := c.2.1 (some true)
  refine .inr ⟨l,k,B.casts c,⟨?_,.inl (base l ⟨one,?_⟩)⟩,?_,.inr ?_⟩
  · exact badge.four.trans_le (Nat.le_add_left _ _)
  · obtain ⟨z,s,hs,eq⟩ := badge
    exact l.val.isolated lift one z hs eq
  · change k.val.size.ends ≤ p.val.size.ends + 4; omega
  change k.val.size.fuel < p.val.size.fuel; unfold Counts.fuel; omega

def Opening := ∀ D : Diagram, 0 < D.n → ∀ g : D.Guard, ∃ G : Set (Material g), Openings G

theorem Opening.theaters (h : Opening) :
    ∃ d ≥ (1:ℝ), ∃ δ ∈ Ioc (0:ℝ) (1/130), ∀ D : Diagram, 0 < D.n →
    ∃ S : Theater D, Separator S.size S.cut ∧ S.Peels d δ := by
  obtain ⟨d,hd,δ,hδ,base⟩ := Bowl.supply
  refine ⟨d,hd,δ,hδ,?_⟩
  intro D hn
  obtain ⟨g⟩ := D.guard
  obtain ⟨lift⟩ := g.lift
  obtain ⟨_,o⟩ := h D hn g
  refine ⟨_,o.separator lift hn,o.peels lift hn ?_⟩
  rintro p ⟨one,⟨a⟩⟩
  refine ⟨one.le,?_⟩
  simp only [Theater.atPlane,Theater.strands,Drawing.theater,one]
  exact base a

#print axioms Openings.separator
#print axioms Openings.peels
#print axioms Opening.theaters

end Diao.Material
end
