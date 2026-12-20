module

public import Diao.Caps

/-! The auxiliary drawing contains the original shadow in the material
and the radial edges in the deleted disks. Degree bounds apply off the
poles, even when the two edges of a subdivided loop have the same pole. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao
open Surgery (Sphere)

namespace Plot.Strings
variable {I : Type} (S : Strings I)

def foot (u : Bool × I) := if u.1 then S.b u.2 else S.a u.2
def atPoint (z : Sphere) := {u | S.foot u = z}
def middle (i) := S.L i \ {S.a i,S.b i}

lemma middle_nonempty (i) : (S.middle i).Nonempty := (S.arcs i).inner

lemma off (i) : S.middle i ⊆ S.Xᶜ := fun _ m h => m.2 (S.pins i _ h m.1)

lemma foot_mem (u) : S.foot u ∈ S.X := by
  unfold foot; split
  · exact S.stop _
  exact S.start _

end Plot.Strings

namespace Material.Caps
variable {D : Diagram} {g : D.Guard} {p : Material g} (C : Caps p) (E : D.Edges p.ends)

abbrev Rod (p : Material g) (E : D.Edges p.ends) := p.Rib E ⊕ Fin p.size.ends

lemma finite : Finite (Rod p E) := by let _ := p.rib_finite E; unfold Rod; infer_instance

lemma rib_sub (i) : (p.ribs E).L i ⊆ p.U :=
  fun _ m => ((p.ribs_cover E).subset (mem_iUnion.mpr ⟨i,m⟩)).1

def rods : Plot.Strings (Rod p E) where
  X := (p.ribs E).X ∪ range C.pole
  fin := (p.ribs E).fin.union (finite_range C.pole)
  a := Sum.elim (p.ribs E).a (C.pole ∘ post p)
  b := Sum.elim (p.ribs E).b p.mark
  L := Sum.elim (p.ribs E).L (fun i => range (C.ray i))
  arcs := by rintro (i|i); exact (p.ribs E).arcs i; exact C.edge i
  start := by rintro (i|i); exact .inl ((p.ribs E).start i); exact .inr (mem_range_self _)
  stop := by rintro (i|i); exact .inl ((p.ribs E).stop i); exact .inl (p.mark_mem E i)
  pins := by
    rintro (i|i) z (m|⟨j,rfl⟩) h
    · exact (p.ribs E).pins _ _ m h
    · exact (C.pole_out j (rib_sub E i h)).elim
    · exact .inr (C.inner h (p.pins_sub E m).1)
    exact .inl (congrArg C.pole (C.from_pole h))
  apart := by
    rintro (i|i) (j|j) z m n out
    · exact congrArg Sum.inl ((p.ribs E).apart i j z m n (fun h => out (.inl h)))
    · exact (out (.inl ((C.inner (i := j) n (rib_sub E i m)).symm ▸ p.mark_mem E j))).elim
    · exact (out (.inl ((C.inner (i := i) m (rib_sub E j n)).symm ▸ p.mark_mem E i))).elim
    obtain ⟨s,rfl⟩ := (show z ∈ range (C.ray i) from m)
    obtain ⟨t,e⟩ := (show C.ray i s ∈ range (C.ray j) from n)
    exact congrArg Sum.inr (C.distinct e.symm (by
      rintro rfl; exact out (.inr ⟨_,(C.zero i).symm⟩)))
  pairs := by
    have ne (j i) : s(C.pole (post p j),p.mark j) ≠ s((p.ribs E).a i,(p.ribs E).b i) := by
      intro h
      apply C.pole_out (post p j)
      rcases Sym2.eq_iff.mp h with ⟨a,_⟩|⟨a,_⟩ <;> rw [a]
      · exact (p.pins_sub E ((p.ribs E).start _)).1
      exact (p.pins_sub E ((p.ribs E).stop _)).1
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl ((p.ribs E).pairs h)
    · exact (ne j i h.symm).elim
    · exact (ne i j h).elim
    rcases Sym2.eq_iff.mp h with ⟨_,b⟩|⟨a,_⟩
    · exact congrArg Sum.inr (p.mark_inj b)
    exact (C.pole_out (post p i) ((show C.pole (post p i) = p.mark j from a).symm ▸ mark_in j)).elim

lemma small : (C.rods E).X.ncard ≤ 3*(4*p.size.crossings+p.size.ends) + p.h := by
  have h := ncard_union_le (p.ribs E).X (range C.pole)
  rw [ncard_range_of_injective C.pole_inj,Nat.card_fin] at h
  exact h.trans (Nat.add_le_add_right (p.ribs_small E) _)

lemma valency {z : Sphere} (off : z ∉ range C.pole) :
    ((C.rods E).atPoint z).ncard ≤ if p.size.crossings = 0 then 2 else 4 := by
  let f (x : Bool × p.Rib E) : Bool × Rod p E := (x.1,.inl x.2)
  let a (i : Fin p.size.ends) : Bool × Rod p E := (true,.inr i)
  have sub : (C.rods E).atPoint z ⊆ f '' p.ports E z ∪ a '' {i | p.mark i = z} := by
    rintro ⟨b,i|i⟩ h
    · exact .inl ⟨(b,i),by cases b <;> exact h,rfl⟩
    cases b
    · exact (off ⟨_,h⟩).elim
    exact .inr ⟨_,h,rfl⟩
  let _ := finite E
  let _ := p.rib_finite E
  refine (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans
    ((Nat.add_le_add (ncard_image_le (toFinite _)) (ncard_image_le (toFinite _))).trans ?_))
  by_cases h : z ∈ range p.mark
  · obtain ⟨i,rfl⟩ := h
    rw [show {j | p.mark j = p.mark i} = {i} by ext; simp [p.mark_inj.eq_iff],ncard_singleton]
    exact (Nat.add_le_add_right (p.mark_degree E i) 1).trans (by split <;> decide)
  rw [show {i | p.mark i = z} = ∅ from eq_empty_iff_forall_notMem.mpr (fun i e => h ⟨i,e⟩),
    ncard_empty,add_zero]
  exact p.ports_le E z

lemma fork {z : Sphere} (off : z ∉ range C.pole) : ((C.rods E).atPoint z).ncard ≤ 4 :=
  (C.valency E off).trans (by split <;> decide)

def shadow := (p.U ∩ D.upper '' D.knot) ∪ ⋃ i, range (C.ray i)

lemma coverage : (⋃ i, (C.rods E).L i) = C.shadow := by
  rw [shadow,← p.ribs_cover E,iUnion_sum]; rfl

#print axioms rods
#print axioms fork
#print axioms coverage

end Material.Caps
end Diao
end
