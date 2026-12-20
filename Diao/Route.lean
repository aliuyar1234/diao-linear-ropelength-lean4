module

public import Diao.Divert

/-! A transverse zero section in the capped drawing. A split is
recorded even at an empty window. Inherited ends are counted by the
side of their germ at the pole, not by the position of the old rim. -/

@[expose] public section

open Function Set Topology Filter

noncomputable section
namespace Diao.Material.Caps
open Surgery (Sphere)
open Plot (Equator)
open Plot.Relief (EndGerm Transverse)

variable {D : Diagram} {g : D.Guard} {p : Material g}

def spoke (C : Caps p) (i) := range (C.ray i) \ {C.pole (post p i),p.mark i}

structure Route (C : Caps p) (q : ℕ) where
  T : Plot.Seam
  E : Equator T
  cross : ∀ i, p.centre i ∉ T.J
  rise : Fin q ↪ ℝ
  hit : ∀ i, rise i ∈ Ioo (0:ℝ) 1 ∧ E.line (0,rise i) ∉ range C.pole ∧
    Transverse E.line C.shadow (rise i)
  full : ∀ y ∈ Icc (0:ℝ) 1, E.line (0,y) ∉ range C.pole → E.line (0,y) ∈ C.shadow → y ∈ range rise
  split : ∀ j, C.pole j ∈ T.J → ∃ y ∈ Ioo (0:ℝ) 1, E.line (0,y) = C.pole j
  pass : Fin p.size.ends → Bool
  stay : ∀ i b, C.pole (post p i) ∈ T.side b → pass i = b
  arm : ∀ i y, y ∈ Ioo (0:ℝ) 1 → E.line (0,y) = C.pole (post p i) → EndGerm E.line (C.spoke i) y (pass i)

variable {C : Caps p} {q : ℕ}

def Route.counts (R : C.Route q) (b : Bool) : Counts :=
  ⟨(p.centre ⁻¹' R.T.side b).ncard, (R.pass ⁻¹' {b}).ncard + q, (C.pole ⁻¹' R.T.side b).ncard + 1⟩

theorem divert (C : Caps p) (E : D.Edges p.ends) (A : Plot.Seam) (along : A.Along (C.rods E)) :
    ∃ R : C.Route (C.toll E A), R.counts = C.cutSize E A := by
  classical
  let _ := finite E
  obtain ⟨V⟩ := Plot.Divert.exists_for along (finite_range C.pole)
  have pole (j) := V.pole (.inr (mem_range_self j)) (mem_range_self j)
  have centre (i b) : p.centre i ∈ V.T.side b ↔ (p.centre i ∈ A.side false ↔ b = false) :=
    V.ordinary (.inl (p.centre_mem E i))
      (by rintro ⟨j,h⟩; exact C.pole_out j (h.symm ▸ (p.eye i).property.2)) b
  have off (i) : p.centre i ∉ V.T.J := by
    by_cases h : p.centre i ∈ A.side false
    · exact (V.T.reg false).off ((centre i false).mpr (iff_of_true h rfl))
    exact (V.T.reg true).off ((centre i true).mpr (iff_of_false h Bool.false_ne_true.symm))
  let pass (i : Fin p.size.ends) := if (C.rods E).middle (.inr i) ⊆ A.side false then false else true
  have law (i b) : pass i = b ↔ i ∈ C.claimed E A b := by
    cases b <;> simp [pass,claimed]
  have stay (i b) (m : C.pole (post p i) ∈ V.T.side b) : pass i = b := by
    have k := (V.fixed_side (.inr (mem_range_self _)) (mem_range_self _) _).mp m
    have sub := A.near _ along ((C.rods E).arcs (.inr i)).ends_mem.1 k
    rw [law]
    cases b
    · exact iff_of_true sub rfl
    obtain ⟨x,h⟩ := (C.rods E).middle_nonempty (.inr i)
    exact iff_of_false (fun n => A.opposite (sub h) (n h)) Bool.false_ne_true.symm
  have sp (j) (h : C.pole j ∈ V.T.J) :=
    V.split _ ⟨.inr (mem_range_self j),(pole j).mp h⟩ (mem_range_self _)
  have arm (i y) (m : y ∈ Ioo (0:ℝ) 1) (e : V.E.line (0,y) = C.pole (post p i)) :
      EndGerm V.E.line (C.spoke i) y (pass i) := by
    have a : C.pole (post p i) ∈ A.J := (pole _).mp (e ▸ (V.E.at_wall _).mpr rfl)
    obtain ⟨t,ht,k,b,h,d⟩ := V.arms (false,.inr i) ⟨a,mem_range_self _⟩
    obtain rfl : y = t := (Prod.mk.inj (V.E.line_inj m ht (e.trans k.symm))).2
    rw [(law _ _).mpr h]; exact d
  have cov : (C.rods E).trace = C.shadow := C.coverage E
  have hit (i) := V.hit i
  have full := V.full
  simp only [cov] at hit full
  let R : C.Route (C.toll E A) := ⟨V.T,V.E,off,V.rise,fun i => ⟨(hit i).1,
    fun n => (hit i).2.1 (.inr n),(hit i).2.2⟩,full,sp,pass,stay,arm⟩
  refine ⟨R,funext fun b => ?_⟩
  have a : p.centre ⁻¹' V.T.side b = handed p A b := Set.ext fun i => centre i b
  have m : pass ⁻¹' {b} = C.claimed E A b := Set.ext fun i => law i b
  have u : C.pole ⁻¹' V.T.side b = C.pole ⁻¹' A.side b := Set.ext fun j =>
    V.fixed_side (.inr (mem_range_self _)) (mem_range_self _) _
  simp only [R,Route.counts,cutSize,a,m,u]

#print axioms divert

end Diao.Material.Caps
end
