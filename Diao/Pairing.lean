module

public import Diao.Neighbours
public import Diao.Primitive

/-! When there are no crossings, every ordinary node belongs to a
strand leading to a pole. This includes both new subdivision points.
Joining two poles cuts the number of windows strictly on both sides. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Material
open Surgery (Sphere)

variable {D : Diagram} {g : D.Guard} {p : Material g} (E : D.Edges p.ends)

def strand (i : p.bars E) := D.upper '' E.closedEdge i.val

lemma strand_part (i : p.bars E) : strand E i ⊆ p.U ∩ D.upper '' D.knot := by
  rw [← p.face E]
  exact image_mono fun _ m => mem_iUnion₂.mpr ⟨i.val,i.property,m⟩

lemma rod_part (i : p.bars E) (j) : (p.ribs E).L (i,j) ⊆ strand E i :=
  (subset_iUnion (fun k => range (E.point (i.val,k))) j).trans (E.thirds_cover i.val).symm.subset

lemma marks_end {x} (h : x ∈ p.ends) : ∃ i, p.mark i = D.upper x :=
  p.mark_iff.mpr ((p.point_range).subset (p.end_bij.mapsTo h))

namespace Caps

variable (C : Caps p)

lemma clean {x} (m : x ∈ p.U) : x ∉ range C.pole := by
  rintro ⟨j,rfl⟩; exact C.pole_out j m

private lemma tag (no : p.size.crossings = 0) (z) (m : z ∈ (C.rods E).X) (off : z ∉ range C.pole) :
    ∃ w ∈ range C.pole, ∀ U, Plot.Region (C.rods E).net.ink U → z ∈ frontier U → w ∈ frontier U := by
  let _ := finite E
  let S := C.rods E
  obtain ⟨⟨b,i,j⟩,rfl⟩ := (show z ∈ (p.ribs E).X from (Or.resolve_right m off))
  obtain ⟨k,hk⟩ := marks_end (p.tips E i.property no).1
  refine ⟨_,mem_range_self (post p k),?_⟩
  intro U h r
  have go {x} (px : x ∈ S.X) (inU : x ∈ p.U) (f : x ∈ frontier U) {a} (mem : x ∈ S.L a) :
      S.L a ⊆ frontier U := S.follows h px f ((C.valency E (C.clean inU)).trans (by simp [no])) mem
  have prev (l : Fin 3) (u : l.val < 2) (next : S.L (.inl (i,⟨l.val+1,by omega⟩)) ⊆ frontier U) :
      S.L (.inl (i,l)) ⊆ frontier U := by
    let a : Rod p E := .inl (i,l)
    let d : Rod p E := .inl (i,⟨l.val+1,by omega⟩)
    have eq : S.b a = S.a d := by
      change E.point (i.val,l) 1 = E.point (i.val,⟨l.val+1,_⟩) 0
      simp [Diagram.Edges.point,Diagram.Edges.time]
    exact go (S.stop a) (rib_sub E (i,l) (S.arcs a).ends_mem.2)
      (next (eq.symm ▸ (S.arcs d).ends_mem.1)) (S.arcs a).ends_mem.2
  have here : S.L (.inl (i,j)) ⊆ frontier U := by
    refine go m (p.pins_sub E (Or.resolve_right m off)).1 r ?_
    cases b
    · exact (S.arcs _).ends_mem.1
    exact (S.arcs _).ends_mem.2
  have first : S.L (.inl (i,0)) ⊆ frontier U := by
    fin_cases j
    · exact here
    · exact prev 0 (by decide) here
    exact prev 0 (by decide) (prev 1 (by decide) here)
  have base : p.mark k = S.a (.inl (i,0)) := by
    change _ = E.point (i.val,0) 0
    simp [hk,Diagram.Edges.point,Diagram.Edges.time,Diagram.Edges.loc]
  have left : p.mark k ∈ frontier U := base.symm ▸ first (S.arcs _).ends_mem.1
  have step := go (S.stop (.inr k)) (mark_in k)
    left (S.arcs (.inr k)).ends_mem.2
  exact step (S.arcs _).ends_mem.1

def Free (A : Plot.Seam) : Prop := ∀ i, (C.rods E).L i ⊆ A.J ∨
    (C.rods E).L i ∩ A.J ⊆ range C.pole

lemma free {A : Plot.Seam} (h : C.Free E A) : A.Along (C.rods E) ∧ C.toll E A = 0 := by
  constructor
  · intro i
    exact (h i).imp_right (fun t _ u m => (C.rods E).off i u (.inr (t ⟨u.1,m⟩)))
  unfold toll
  rw [show A.entrances (C.rods E) (range C.pole) = ∅ from ?_,ncard_empty]
  apply eq_empty_iff_forall_notMem.mpr
  rintro u ⟨⟨hit,off⟩,s⟩
  have sub := (h u.2).resolve_right fun a => off (a ⟨(C.rods E).on_rod u,hit⟩)
  obtain ⟨x,mem⟩ := (C.rods E).middle_nonempty u.2
  exact A.shores.left.off (s mem) (sub mem.1)

theorem pair (no : p.size.crossings = 0) (many : 1 < p.h) :
    ∃ A : Plot.Seam, C.Free E A ∧ ∀ b, (C.cutSize E A b).windows < p.h := by
  have size : 1 < (range C.pole).ncard := by rw [ncard_range_of_injective C.pole_inj,Nat.card_fin]; exact many
  have one : ∀ i, (C.rods E).a i ∉ range C.pole ∨ (C.rods E).b i ∉ range C.pole := by
    rintro (i|i)
    · exact .inl (C.clean (p.pins_sub E ((p.ribs E).start i)).1)
    exact .inr (C.clean (mark_in _))
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,ne,A,eq⟩ := (C.rods E).neighbours subset_union_right size one
    (C.tag E no)
  refine ⟨A,fun i => .inr ?_,?_⟩
  · intro z h
    exact (pair_subset_iff.mpr ⟨mem_range_self x,mem_range_self y⟩)
      (eq.subset ⟨h.2,(C.rods E).rod _ h.1⟩)
  intro b
  let W := C.pole ⁻¹' A.side b
  have sub : {x,y} ⊆ Wᶜ := fun i m k => (A.reg b).off k
    (eq.symm.subset ((pair_subset_iff.mpr ⟨Or.inl rfl,Or.inr rfl⟩ :
      {x,y} ⊆ C.pole ⁻¹' {C.pole x,C.pole y}) m)).1
  have two := ncard_le_ncard sub
  rw [ncard_pair (fun e => ne (congrArg C.pole e))] at two
  have all := ncard_add_ncard_compl W
  rw [Nat.card_fin] at all
  change W.ncard+1 < p.h; omega

#print axioms pair

end Caps
end Diao.Material
end
