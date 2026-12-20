module

public import Diao.Clocks
public import Diao.Primitive
public import Diao.Drawing

/-!
The projection data needed at a cut. The input is an embedding of the
unthickened stencil with a one-way label test. The two end counts, the
count of windows, the entire seam relation and the vanishing of the lift
on the connector are consequences, not extra requirements.
-/

@[expose] public section

open Function Topology Set Metric

noncomputable section
namespace Diao.Material

open Surgery (Sphere)

variable {D : Diagram} {g : D.Guard} {R : ℕ}

theorem unique_name (p : Material g) {i : Fin p.h} {x y w}
    (hx : p.r i x w) (hy : p.r i y w) : x = y := by
  obtain ⟨a,rfl,rfl⟩ := ((p.names i).names _ _).mp hx
  obtain ⟨b,rfl,e⟩ := ((p.names i).names _ _).mp hy
  exact congrArg _ (sigma_mk_injective e)

theorem core_side (p : Material g) (c : D.crossings) {x}
    (m : x ∈ (g.disk c).land '' ball 0 3) : x ∈ p.U ↔ D.upper c ∈ p.U := by
  let S := (g.disk c).land '' ball 0 3
  have sub : S ⊆ g.core := fun _ h => mem_iUnion.mpr ⟨c,h⟩
  have con : IsPreconnected S := (convex_ball _ _).isPreconnected.image _
    (g.disk c).emb.continuous.continuousOn
  have a : D.upper c ∈ S := ⟨0,mem_ball_self (by norm_num),(g.disk c).origin⟩
  exact ⟨fun h => by_contra fun n => disjoint_left.mp (Paint.side con p.closed
    (p.clear.mono_left sub) a n) m h,fun h => by_contra fun n => disjoint_left.mp
      (Paint.side con p.closed (p.clear.mono_left sub) m n) a h⟩

abbrev widths (f : Gate → Material g) := fun w => (f w).h

structure Stencil (f : Gate → Material g) (s : Score (widths f) R) where
  sheet : s.Board → Sphere
  cont : Continuous sheet
  inj : Injective sheet
  over : (f (some false)).U ∪ (f (some true)).U ∪ range sheet = (f none).U
  narrow : ∀ b, Disjoint (interior (f (some b)).U) (range sheet)
  path : ∀ x, sheet x ∈ D.upper '' D.knot ↔ x ∈ s.path
  tick : ∀ i y, (f (s.gate i)).r (s.rank i) (sheet (s.point i y)) ⟨s.count i,s.dial i y⟩

namespace Stencil

variable {f : Gate → Material g} {s : Score (widths f) R} (a : Stencil f s)

include a in
theorem count (i) : s.count i = (f (s.gate i)).n (s.serial i) := by
  obtain ⟨_,_,e⟩ := (((f (s.gate i)).names (s.serial i)).names _ _).mp (a.tick i 0)
  exact (Sigma.mk.inj e).1

theorem name (i x w) : (f (s.gate i)).r (s.rank i) x w ↔
    ∃ y, x = a.sheet (s.point i y) ∧ w = ⟨s.count i,s.dial i y⟩ := by
  constructor
  · intro given
    obtain ⟨t,_,ht⟩ := (((f (s.gate i)).names (s.serial i)).names x w).mp given
    have shape : w.1 = s.count i := (congrArg Sigma.fst ht).trans (a.count i).symm
    have pre : ∃ y, w = ⟨s.count i,s.dial i y⟩ := by
      rcases w with ⟨n,z⟩
      change n = s.count i at shape
      subst n
      exact ⟨(s.dial i).symm z,congrArg _ ((s.dial i).apply_symm_apply z).symm⟩
    obtain ⟨y,rfl⟩ := pre
    exact ⟨y,(f _).unique_name (i := s.serial i) given (a.tick i y),rfl⟩
  rintro ⟨y,rfl,rfl⟩; exact a.tick i y

include a in
theorem old : (f none).size.ends = s.kept false + s.kept true := by
  rw [← s.parent_ends,← s.by_gate (fun w => (f w).n) s.count a.count]; rfl

include a in
theorem population (b : Bool) : (f (some b)).size.ends = s.kept b + s.through := by
  rw [← s.child_ends,← s.by_gate (fun w => (f w).n) s.count a.count]; rfl

include a in
theorem conservation : (f (some false)).size.ends + (f (some true)).size.ends =
    (f none).size.ends + 2*s.through := by
  rw [a.population,a.population,a.old]; omega

theorem overlap (b : Bool) : (f (some b)).U ∩ range a.sheet ⊆ frontier (f (some b)).U :=
  fun _ h => ⟨subset_closure h.1,fun m => disjoint_left.mp (a.narrow b) m h.2⟩

theorem away (cross : (f none).active ⊆ (f (some false)).active ∪ (f (some true)).active) :
    Disjoint g.core (range a.sheet) := by
  rw [disjoint_left]
  intro x hx hit
  obtain ⟨c,m⟩ := mem_iUnion.mp hx
  have p : x ∈ (f none).U := a.over.subset (.inr hit)
  have miss (b : Bool) (h : (c:Space) ∈ (f (some b)).active) : False :=
    disjoint_left.mp (f (some b)).clear hx
      (a.overlap b ⟨((f _).core_side c m).mpr h.2,hit⟩)
  exact (cross ⟨c.property,((f _).core_side c m).mp p⟩).elim (miss false) (miss true)

include a in
theorem flat (lift : g.Lift)
    (cross : (f none).active ⊆ (f (some false)).active ∪ (f (some true)).active) :
    Nonempty (s.Flat D lift.v (U ∘ f) (r ∘ f)) := by
  obtain ⟨d,path,edge⟩ := s.unroll
  let _ := s.compact_surface
  have emb := (a.cont.comp d.continuous).isClosedEmbedding (a.inj.comp d.injective)
  refine ⟨a.sheet ∘ d,emb,?_,?_,?_,?_,s.simple,s.simple_oriented,?_⟩
  · rw [d.surjective.range_comp]; exact a.over
  · intro b
    rw [d.surjective.range_comp,comp_apply,comp_apply,labels]; exact a.overlap b
  · intro x hx h
    rw [d.surjective.range_comp] at h
    exact lift.off x hx (fun m => disjoint_left.mp (a.away cross) m h)
  · ext y; exact (a.path _).trans (path y)
  intro i x w
  simp only [comp_apply,edge,s.simple_names]; exact a.name i x w

#print axioms conservation
#print axioms away
#print axioms flat

end Stencil
end Diao.Material
end
