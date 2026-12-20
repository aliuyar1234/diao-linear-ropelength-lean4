module

public import Diao.Ribs
public import Diao.Transfers

/-! Degrees are counted before adding the radial edges in the window disks. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Material
open Surgery (Sphere)
open Diagram.Edges

variable {D : Diagram} {g : D.Guard} (p : Material g) (E : D.Edges p.ends)

lemma centre_inj : Injective p.centre := by
  intro i j h
  exact p.eye.injective (Subtype.ext (D.upper_inj (Diagram.crossing_in ⟨_,(p.eye i).property.1⟩)
    (Diagram.crossing_in ⟨_,(p.eye j).property.1⟩) h))

lemma mark_inj : Injective p.mark := p.point_inj.comp p.stitch.injective

lemma mark_iff {z} : z ∈ range p.mark ↔ z ∈ frontier p.U ∩ D.upper '' D.knot := by
  rw [show p.mark = p.point ∘ p.stitch from rfl,p.stitch.surjective.range_comp,p.point_range]

lemma pins_sub : (p.ribs E).X ⊆ p.U ∩ D.upper '' D.knot := by
  rw [← p.ribs_cover E]
  rintro _ ⟨⟨b,i⟩,rfl⟩
  exact mem_iUnion.mpr ⟨i,if b then 1 else 0,rfl⟩

lemma dot {x : Space} (hx : x ∈ p.active ∪ p.ends) : D.upper x ∈ (p.ribs E).X := by
  have h : x ∈ E.portion p.inside := by
    rcases hx with h|h
    · exact (p.trace E).symm.subset ⟨Diagram.crossing_in ⟨_,h.1⟩,h.2⟩
    exact (p.shared E h).1
  obtain ⟨i,hb,t,ht,rfl⟩ := mem_iUnion₂.mp h
  have bad : t ∉ Ioo (0:ℝ) 1 := fun m => (E.off_iff i ht).mpr m (hx.imp_left And.left)
  rcases ht.1.eq_or_lt with eq|lt
  · subst t
    exact ⟨(false,⟨i,hb⟩,0),by simp [knotPoint,Diagram.Edges.point,addr,time,loc]⟩
  obtain rfl := ht.2.eq_or_lt.resolve_right (fun k => bad ⟨lt,k⟩)
  exact ⟨(true,⟨i,hb⟩,2),by norm_num [knotPoint,Diagram.Edges.point,addr,time,loc]⟩

lemma centre_mem (i) : p.centre i ∈ (p.ribs E).X := p.dot E (.inl (p.eye i).property)

lemma mark_mem (i) : p.mark i ∈ (p.ribs E).X := by
  obtain ⟨x,h,e⟩ := p.end_bij.surjOn (mem_range_self (p.stitch i))
  exact (show D.upper x = p.mark i from e) ▸ p.dot E (.inr h)

def ports (z : Sphere) := {u | p.knotPoint E u = z}

def dartOf (u : Bool × p.Rib E) : p.Dart := (u.1,u.2.1.val)

private lemma extreme {x : Space} (hx : x ∈ D.crossings ∪ p.ends) {u}
    (m : u ∈ p.ports E (D.upper x)) :
    p.dartOf E u ∈ p.here E x ∧ u.2.2 = if u.1 then 2 else 0 := by
  have h : x ∈ D.shadow := hx.elim (fun k => Diagram.crossing_in ⟨_,k⟩) And.left
  have eq := D.upper_inj (E.closed_sub _ (mem_image_of_mem _
    (valid u.2.2 (if u.1 then 1 else 0)))) h (show p.knotPoint E u = _ from m)
  have out : time u.2.2 (if u.1 then 1 else 0) ∉ Ioo (0:ℝ) 1 := fun k =>
    (E.off_iff _ (valid _ _)).mpr k (eq.symm ▸ hx)
  obtain ⟨b,i,j⟩ := u
  refine ⟨⟨i.property,?_⟩,?_⟩ <;> cases b <;> fin_cases j <;>
    norm_num [time,tip,dartOf] at eq ⊢ <;> first | assumption | norm_num [time] at out

theorem ports_at {x : Space} (hx : x ∈ D.crossings ∪ p.ends) :
    (p.ports E (D.upper x)).ncard ≤ (p.here E x).ncard := by
  let _ := E.finite.to_subtype
  refine ncard_le_ncard_of_injOn (p.dartOf E) (fun _ m => (p.extreme E hx m).1) ?_
  intro u m v k e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact Prod.ext a (Prod.ext (Subtype.ext b) (by
    rw [(p.extreme E hx m).2,(p.extreme E hx k).2,a]))

theorem mark_degree (i) : (p.ports E (p.mark i)).ncard ≤ 1 := by
  obtain ⟨x,h,e⟩ := p.end_bij.surjOn (mem_range_self (p.stitch i))
  exact (show D.upper x = p.mark i from e) ▸ (p.ports_at E (.inr h)).trans (p.one E h).le

theorem ports_le (z : Sphere) :
    (p.ports E z).ncard ≤ if p.size.crossings = 0 then 2 else 4 := by
  let _ := p.rib_finite E
  by_cases v : ∃ x ∈ D.crossings ∪ p.ends, D.upper x = z
  · obtain ⟨x,h,rfl⟩ := v
    apply (p.ports_at E h).trans
    let _ := E.finite.to_subtype
    split
    · rename_i none
      rcases h with hx|hx
      · have empty : p.active = ∅ := (ncard_eq_zero (D.finite_crossings.inter_of_left _)).mp none
        have no : p.here E x = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro i ⟨m,rfl⟩
          exact disjoint_left.mp p.regular hx (by simpa [empty] using p.vertex E i m)
        simp [no]
      rw [p.one E hx]; decide
    refine (ncard_le_ncard (show p.here E x ⊆ p.flags E x from fun _ a => a.2)).trans ?_
    rw [p.total E h]; split <;> norm_num
  have inj : InjOn Prod.fst (p.ports E z) := by
    rintro ⟨b,i,j⟩ m ⟨d,k,l⟩ h e
    change b = d at e; subst d
    let t : unitInterval := if b then 1 else 0
    have eq : E.point (i.val,j) t = E.point (k.val,l) t := (Eq.trans m (Eq.symm h))
    have good := (E.off_iff i.val (valid j t)).mp (fun hit => v ⟨_,hit,m⟩)
    obtain ⟨u,w⟩ := E.loc_eq (i := i.val) (j := k.val) good (valid l t) eq
    have jl : j = l := Fin.ext (by
      exact_mod_cast add_right_cancel ((div_left_inj₀ (by norm_num : (3:ℝ) ≠ 0)).mp w))
    rw [jl,show i = k from Subtype.ext u]
  rw [← inj.ncard_image]
  exact (ncard_le_card _).trans (by split <;> simp [Nat.card_eq_fintype_card])

#print axioms dot
#print axioms mark_degree
#print axioms ports_le

end Diao.Material
end
