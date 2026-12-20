module

public import Diao.Material
import Mathlib.Data.Set.Card.Arithmetic

/-!
Restrict the diagram to any one material. The bars are the full edges,
even in the presence of loops. The flags count *incidences*: four at
each retained crossing and exactly one at each rim mark.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Material

variable {D : Diagram} {g : D.Guard} (p : Material g) (E : D.Edges p.ends)

def inside := D.upper ⁻¹' interior p.U
def outside := D.upper ⁻¹' p.Uᶜ
def bars := E.indices p.inside

theorem dis : Disjoint p.inside p.outside := (disjoint_compl_right.mono_left interior_subset).preimage _

theorem split : p.bars E ∪ E.indices p.outside = univ := by
  refine E.all_sides (isOpen_interior.preimage D.continuous_upper)
    (p.closed.isOpen_compl.preimage D.continuous_upper) p.dis ?_
  intro x hx
  by_cases h : D.upper x ∈ p.U
  · exact Or.inl (by_contra fun n => hx.2 ⟨hx.1,subset_closure h,n⟩)
  exact .inr h

theorem shared {x} (hx : x ∈ p.ends) :
    x ∈ E.portion p.inside ∩ E.portion p.outside := by
  have lim := p.both _ ((projection _).mapsTo hx)
  rw [← (projection (D := D) (interior p.U)).image_eq,← (projection (D := D) p.Uᶜ).image_eq] at lim
  exact ⟨E.approaching (p.split E) (isOpen_interior.preimage D.continuous_upper) p.dis hx.1 lim.1,
    E.approaching ((union_comm _ _).trans (p.split E))
      (p.closed.isOpen_compl.preimage D.continuous_upper) p.dis.symm hx.1 lim.2⟩

theorem trace : E.portion p.inside = D.shadow ∩ D.upper ⁻¹' p.U := by
  apply subset_antisymm
  · intro x hx
    exact ⟨E.portion_sub _ hx,by_contra fun n => disjoint_left.mp (E.outside
      (p.closed.isOpen_compl.preimage D.continuous_upper) p.dis) hx n⟩
  intro x hx
  by_cases a : D.upper x ∈ interior p.U
  · exact ((E.pieces (p.split E)).symm.subset hx.1).resolve_right
      fun h => disjoint_left.mp (E.outside (isOpen_interior.preimage D.continuous_upper) p.dis.symm) h a
  exact (p.shared E ⟨hx.1,subset_closure hx.2,a⟩).1

theorem face : D.upper '' E.portion p.inside = p.U ∩ D.upper '' D.knot := by
  rw [p.trace E,(projection p.U).image_eq]

abbrev Dart := Bool × D.sites p.ends

def tip (d : p.Dart) := E.path d.2 (if d.1 then 1 else 0)

lemma tip_in (d : p.Dart) : p.tip E d ∈ E.closedEdge d.2 :=
  ⟨_,by split <;> norm_num,rfl⟩

theorem tip_site (d : p.Dart) : p.tip E d ∈ D.crossings ∪ p.ends := by
  rcases d with ⟨_|_,i⟩
  · exact by_contra fun n => lt_irrefl _ (((E.off_iff i (left_mem_Icc.mpr zero_le_one)).mp n).1)
  exact by_contra fun n => lt_irrefl _ (((E.off_iff i (right_mem_Icc.mpr zero_le_one)).mp n).2)

def flags (x : Space) := {d : p.Dart | p.tip E d = x}
def here (x : Space) := {d : p.Dart | d.2 ∈ p.bars E ∧ p.tip E d = x}

open scoped Classical in
theorem total {x} (hx : x ∈ D.crossings ∪ p.ends) :
    (p.flags E x).ncard = (if x ∈ D.crossings then 4 else 2) := by
  classical
  let _ : Finite (D.sites p.ends) := E.finite.to_subtype
  let s := {i | E.path i 0 = x}
  let t := {i | E.path i 1 = x}
  have parts : p.flags E x = {false} ×ˢ s ∪ {true} ×ˢ t := by
    ext ⟨_|_,i⟩ <;> simp [flags,tip,s,t]
  have off : Disjoint ({false} ×ˢ s) ({true} ×ˢ t) := by
    rw [disjoint_left]; rintro ⟨_|_,i⟩ <;> simp
  rw [parts,ncard_union_eq off,ncard_prod,ncard_prod,ncard_singleton,ncard_singleton,
    one_mul,one_mul,(E.incidences x hx).1,(E.incidences x hx).2]
  split <;> rfl

theorem vertex (d : p.Dart) (hd : d.2 ∈ p.bars E) : p.tip E d ∈ p.active ∪ p.ends := by
  rcases p.tip_site E d with h|h
  · have m : p.tip E d ∈ E.portion p.inside := mem_iUnion₂.mpr ⟨_,hd,p.tip_in E d⟩
    exact .inl ⟨h,((p.trace E).subset m).2⟩
  exact .inr h

theorem four {x} (hx : x ∈ p.active) : (p.here E x).ncard = 4 := by
  classical
  have mem : x ∈ p.inside := by_contra fun n => disjoint_left.mp p.clear (visible ⟨x,hx.1⟩)
    ⟨subset_closure hx.2,n⟩
  have all : p.here E x = p.flags E x := by
    refine subset_antisymm (fun _ h => h.2) fun d h => ⟨?_,h⟩
    refine ((p.split E).symm.subset (mem_univ d.2)).resolve_right fun out => ?_
    exact disjoint_left.mp (E.outside (isOpen_interior.preimage D.continuous_upper) p.dis.symm)
      (mem_iUnion₂.mpr ⟨_,out,p.tip_in E d⟩) (Eq.symm h ▸ mem)
  rw [all,p.total E (.inl hx.1),ite_eq_left hx.1]

theorem one {x} (hx : x ∈ p.ends) : (p.here E x).ncard = 1 := by
  classical
  let _ : Finite (D.sites p.ends) := E.finite.to_subtype
  have hit {V} (h : x ∈ E.portion V) : ∃ d : p.Dart, d.2 ∈ E.indices V ∧ p.tip E d = x := by
    obtain ⟨i,hi,k|k⟩ := E.endpoint hx h
    · exact ⟨(false,i),hi,k⟩
    exact ⟨(true,i),hi,k⟩
  obtain ⟨a,b⟩ := p.shared E hx
  obtain ⟨d,m,n⟩ := hit a
  obtain ⟨e,h,k⟩ := hit b
  have pos := (ncard_pos (s := p.here E x)).mpr ⟨d,m,n⟩
  have size := p.total E (.inr hx)
  rw [ite_eq_right (fun y => disjoint_left.mp p.regular y hx)] at size
  have sub : insert e (p.here E x) ⊆ p.flags E x := insert_subset k fun _ hi => hi.2
  have add := ncard_le_ncard sub
  rw [size,ncard_insert_of_notMem (show e ∉ p.here E x from fun y =>
    disjoint_left.mp (E.unique_side p.dis) y.1 h)] at add
  omega

private theorem group {A : Set Space} (fin : A.Finite) {n : ℕ}
    (num : ∀ x ∈ A, (p.here E x).ncard = n) : (⋃ x ∈ A, p.here E x).ncard = n * A.ncard := by
  classical
  let _ : Finite (D.sites p.ends) := E.finite.to_subtype
  have dis : A.PairwiseDisjoint (p.here E) := fun _ _ _ _ diff => disjoint_left.mpr
    fun _ u v => diff (u.2.symm.trans v.2)
  rw [fin.ncard_biUnion (fun _ _ => toFinite _) dis, finsum_mem_eq_finite_toFinset_sum _ fin,
    Finset.sum_congr rfl (g := fun _ => n) (fun x hx => num x (fin.mem_toFinset.mp hx)),
    Finset.sum_const,smul_eq_mul,mul_comm,ncard_eq_toFinset_card A fin]

theorem handshaking : 2 * (p.bars E).ncard = 4 * p.size.crossings + p.size.ends := by
  let _ : Finite (D.sites p.ends) := E.finite.to_subtype
  have eq : (univ : Set Bool) ×ˢ p.bars E =
      (⋃ x ∈ p.active, p.here E x) ∪ ⋃ x ∈ p.ends, p.here E x := by
    rw [← biUnion_union]
    ext d; constructor
    · exact fun h => mem_iUnion₂.mpr ⟨_,p.vertex E d h.2,h.2,rfl⟩
    intro h
    obtain ⟨_,_,m,_⟩ := mem_iUnion₂.mp h
    exact ⟨trivial,m⟩
  have apart : Disjoint (⋃ x ∈ p.active, p.here E x) (⋃ x ∈ p.ends, p.here E x) := by
    rw [disjoint_left]
    intro d a b
    obtain ⟨_,ha,_,rfl⟩ := mem_iUnion₂.mp a
    obtain ⟨_,hb,_,rfl⟩ := mem_iUnion₂.mp b
    exact disjoint_left.mp p.regular ha.1 hb
  apply_fun ncard at eq
  have fin : p.active.Finite := D.finite_crossings.inter_of_left _
  rw [ncard_prod,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_bool,ncard_union_eq apart,p.group E fin
    (fun _ => p.four E),p.group E p.ends_finite (fun _ => p.one E),p.tally,one_mul] at eq
  exact eq

#print axioms face
#print axioms one
#print axioms four
#print axioms handshaking

end Diao.Material
end
