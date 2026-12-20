module

public import Diao.Arcs
import Mathlib.Topology.UrysohnsLemma

/-!
The actual projected graph. A crossing has two signed visits, each of
which is both the start and the end of exactly one oriented edge. Extra
cut points are single visits. This construction takes place *before* any
separator, with no given rotation system or combinatorial diagram.
-/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao.Diagram

variable (D : Diagram)

def shadow := foot D.d '' D.knot

def over := {x | x ∈ D.knot ∧ ∃ y ∈ D.knot, foot D.d x = foot D.d y ∧
  height D.d y < height D.d x}

def under := {x | x ∈ D.knot ∧ ∃ y ∈ D.knot, foot D.d x = foot D.d y ∧
  height D.d x < height D.d y}

private lemma fibre {x y z : Space} (hx : x ∈ D.knot) (hy : y ∈ D.knot) (hz : z ∈ D.knot)
    (hxy : foot D.d x = foot D.d y) (hxz : foot D.d x = foot D.d z)
    (ne : height D.d x ≠ height D.d y) : x = z ∨ y = z :=
  (D.regular.eq_or_eq_or_eq_of_apply_eq hx hy hz hxy hxz).resolve_left
    (fun e => ne (congrArg _ e))

theorem split : D.visits = D.under ∪ D.over := by
  ext x
  rw [D.mem_visits]
  constructor
  · rintro ⟨hx,y,hy,ne,e⟩
    rcases (D.height_ne ne e).lt_or_gt with h|h
    · exact .inr ⟨hx,y,hy,e.symm,h⟩
    exact .inl ⟨hx,y,hy,e.symm,h⟩
  rintro (⟨hx,y,hy,e,lt⟩|⟨hx,y,hy,e,lt⟩)
  · exact ⟨hx,y,hy,fun h => lt.ne (congrArg _ h.symm),e.symm⟩
  exact ⟨hx,y,hy,fun h => lt.ne (congrArg _ h),e.symm⟩

theorem separate : Disjoint D.under D.over := by
  rw [disjoint_left]
  rintro x ⟨hx,y,hy,e,lt⟩ ⟨_,z,hz,f,gt⟩
  rcases D.fibre hx hy hz e f lt.ne with rfl|rfl <;> linarith

theorem signs : BijOn (foot D.d) D.under D.crossings ∧ BijOn (foot D.d) D.over D.crossings := by
  have maps : MapsTo (foot D.d) (D.under ∪ D.over) D.crossings :=
    D.split ▸ mapsTo_image _ _
  have onto (w) (hw : w ∈ D.crossings) : w ∈ foot D.d '' D.under ∧ w ∈ foot D.d '' D.over := by
    obtain ⟨x,hx,rfl⟩ := hw
    rw [D.split] at hx
    rcases hx with h|h
    · obtain ⟨a,y,b,e,l⟩ := h
      exact ⟨⟨x,⟨a,y,b,e,l⟩,rfl⟩,y,⟨b,x,a,e.symm,l⟩,e.symm⟩
    obtain ⟨a,y,b,e,l⟩ := h
    exact ⟨⟨y,⟨b,x,a,e.symm,l⟩,e.symm⟩,x,⟨a,y,b,e,l⟩,rfl⟩
  refine ⟨⟨maps.mono_left subset_union_left,?_,fun w hw => (onto w hw).1⟩,
    ⟨maps.mono_left subset_union_right,?_,fun w hw => (onto w hw).2⟩⟩
  · rintro x ⟨hx,y,hy,e,lt⟩ z hz f
    exact (D.fibre hx hy hz.1 e f lt.ne).resolve_right fun eq =>
      disjoint_left.mp D.separate hz (eq ▸ show y ∈ D.over from ⟨hy,x,hx,e.symm,lt⟩)
  rintro x ⟨hx,y,hy,e,lt⟩ z hz f
  exact (D.fibre hx hy hz.1 e f lt.ne.symm).resolve_right fun eq =>
    disjoint_left.mp D.separate (eq ▸ show y ∈ D.under from ⟨hy,x,hx,e.symm,lt⟩) hz

theorem finite_under : D.under.Finite := D.finite_visits.subset (D.split ▸ subset_union_left)
theorem finite_over : D.over.Finite := D.finite_visits.subset (D.split ▸ subset_union_right)

theorem visits_count : D.visits.ncard = 2*D.n := by
  rw [D.split,ncard_union_eq D.separate D.finite_under D.finite_over,D.signs.1.ncard_eq,
    D.signs.2.ncard_eq,two_mul,n]

/-- Lifts of opposite prescribed signs supported over an arbitrarily
small open neighborhood of the crossings, with no imposed smoothness. -/
theorem local_lift {U : Set Space} (hu : IsOpen U) (sub : D.crossings ⊆ U) {b : ℝ} (hb : 0 < b) :
    ∃ h : C(Space,ℝ), D.KeepsOver h ∧ (∀ x, |h x| ≤ b) ∧
      (∀ x, foot D.d x ∉ U → h x = 0) ∧ (∀ x ∈ D.under, h x = -b) ∧ (∀ x ∈ D.over, h x = b) ∧
      Isotopic D.knot (D.resolution h) := by
  obtain ⟨f,f₀,f₁,bf⟩ := exists_continuous_zero_one_of_isClosed D.finite_under.isClosed
    D.finite_over.isClosed D.separate
  obtain ⟨g,g₀,g₁,bg⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl
    D.finite_crossings.isClosed (disjoint_left.mpr (fun x hx hy => hx (sub hy)))
  let h : C(Space,ℝ) := ⟨fun x => b*((2*f x-1)*g (foot D.d x)),by fun_prop⟩
  have peak (x : Space) (hx : x ∈ D.visits) : g (foot D.d x) = 1 := g₁ ⟨x,hx,rfl⟩
  have lower (x) (hx : x ∈ D.under) : h x = -b := by
    change b*((2*f x-1)*g (foot D.d x)) = _
    rw [peak x (D.split.symm ▸ mem_union_left _ hx),show f x = 0 from f₀ hx]
    ring
  have upper (x) (hx : x ∈ D.over) : h x = b := by
    change b*((2*f x-1)*g (foot D.d x)) = _
    rw [peak x (D.split.symm ▸ mem_union_right _ hx),show f x = 1 from f₁ hx]
    ring
  have keeps : D.KeepsOver h := by
    intro x hx y hy e lt
    rw [lower x ⟨hx,y,hy,e,lt⟩,upper y ⟨hy,x,hx,e.symm,lt⟩]
    linarith
  refine ⟨h,keeps,?_,?_,lower,upper,D.isotopic_resolution h.continuous.continuousOn keeps⟩
  · intro x
    change |b*((2*f x-1)*g (foot D.d x))| ≤ b
    rw [abs_mul,abs_of_pos hb,abs_mul,abs_of_nonneg (bg _).1]
    apply mul_le_of_le_one_right hb.le
    exact (mul_le_of_le_one_right (abs_nonneg _) (bg _).2).trans
      (abs_le.mpr ⟨by linarith [(bf x).1],by linarith [(bf x).2]⟩)
  intro x hx
  change b*((2*f x-1)*g (foot D.d x)) = 0
  rw [show g (foot D.d x) = 0 from g₀ hx,mul_zero,mul_zero]

def added (T : Set Space) := D.knot ∩ foot D.d ⁻¹' T
def sites (T : Set Space) := D.visits ∪ D.added T

variable {T : Set Space}

theorem singles (off : Disjoint D.crossings T) (sub : T ⊆ D.shadow) :
    BijOn (foot D.d) (D.added T) T ∧ Disjoint D.visits (D.added T) := by
  have apart : Disjoint D.visits (D.added T) := disjoint_left.mpr fun x hx hy =>
    disjoint_left.mp off (mem_image_of_mem _ hx) hy.2
  refine ⟨⟨fun _ hx => hx.2,?_,?_⟩,apart⟩
  · intro x hx y hy e
    exact by_contra fun ne => disjoint_left.mp apart
      (D.mem_visits.mpr ⟨hx.1,y,hy.1,Ne.symm ne,e.symm⟩) hx
  intro z hz
  obtain ⟨x,hx,rfl⟩ := sub hz
  exact ⟨x,⟨hx,hz⟩,rfl⟩

theorem subdivided (hn : 0 < D.n) (ht : T.Finite) (off : Disjoint D.crossings T)
    (sub : T ⊆ D.shadow) : (D.sites T).Finite ∧ (D.sites T).ncard = 2*D.n + T.ncard ∧
      Nonempty (Arcs D.knot (D.sites T)) := by
  obtain ⟨bij,dis⟩ := D.singles off sub
  have ha := ht.of_injOn bij.mapsTo bij.injOn
  have fin := D.finite_visits.union ha
  have num : (D.sites T).ncard = 2*D.n + T.ncard := by
    rw [sites,ncard_union_eq dis D.finite_visits ha,bij.ncard_eq,D.visits_count]
  have ne : (D.sites T).Nonempty := (ncard_pos (s := D.sites T) fin).mp (by rw [num]; omega)
  have tame : Tame D.knot := ⟨D.poly,.refl _⟩
  obtain ⟨γ,P,simple,eq⟩ := tame.trace
  have incl : D.sites T ⊆ D.knot := union_subset (fun _ hx => (D.mem_visits.mp hx).1)
    inter_subset_left
  exact ⟨fin,num,eq ▸ simple.subdivide fin ne (incl.trans eq.symm.subset)⟩

#print axioms visits_count
#print axioms local_lift
#print axioms subdivided

end Diao.Diagram
end
