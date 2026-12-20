module

public import Diao.Pairing

/-! In a disk with at least two chords, close one chord through the
pole. Choose as the inward side the one containing another mark. No
choice of an innermost chord or bound on the number of chords is needed. -/

@[expose] public section

open Set Function Topology TauCeti

noncomputable section
namespace Diao.Material
open Surgery (Sphere)

variable {D : Diagram} {g : D.Guard} {p : Material g} (E : D.Edges p.ends)

private lemma hit_tip {i : p.bars E} {x} (m : x ∈ E.closedEdge i.val)
    (h : x ∈ D.crossings ∪ p.ends) : ∃ b, p.tip E (b,i.val) = x := by
  obtain ⟨t,⟨l,r⟩,rfl⟩ := m
  rcases l.eq_or_lt with a|a
  · rw [← a]; exact ⟨false,rfl⟩
  rw [r.eq_or_lt.resolve_right (fun k => (E.off_iff _ ⟨l,r⟩).mpr ⟨a,k⟩ h)]
  exact ⟨true,rfl⟩

lemma strand_unique (no : p.size.crossings = 0) {i j : p.bars E} {z}
    (m : z ∈ strand E i) (n : z ∈ strand E j) : i = j := by
  let _ := E.finite.to_subtype
  obtain ⟨x,u,rfl⟩ := m; obtain ⟨y,v,e⟩ := n
  obtain rfl : y = x := D.upper_inj (E.closed_sub j.val v) (E.closed_sub i.val u) e
  by_cases h : y ∈ D.crossings ∪ p.ends
  · obtain ⟨a,p₀⟩ := hit_tip E (i := i) u h
    obtain ⟨b,q⟩ := hit_tip E (i := j) v h
    have w : y ∈ p.ends := by
      have t := p.tips E i.property no
      rw [← p₀]; cases a
      · exact t.1
      exact t.2.1
    have eq := (ncard_le_one_iff (toFinite _)).mp (p.one E w).le
      (show (a,i.val) ∈ p.here E y from ⟨i.property,p₀⟩) (show (b,j.val) ∈ p.here E y from ⟨j.property,q⟩)
    exact Subtype.ext (congrArg Prod.snd eq)
  obtain ⟨s,hs,rfl⟩ := u; obtain ⟨t,ht,d⟩ := v
  exact Subtype.ext (E.unique_off ((E.off_iff _ hs).mp h) ((E.off_iff _ ht).mp (d.symm ▸ h)) d.symm).1

lemma strand_path (no : p.size.crossings = 0) (i : p.bars E) :
    ∃ a b, a ≠ b ∧ ∃ P : Path (p.mark a) (p.mark b), Injective P ∧ range P = strand E i ∧
      ∀ j, p.mark j ∈ strand E i → j = a ∨ j = b := by
  obtain ⟨l,r,ne⟩ := p.tips E i.property no
  obtain ⟨a,ha⟩ := marks_end l; obtain ⟨b,hb⟩ := marks_end r
  let P : Path (p.mark a) (p.mark b) :=
    ⟨⟨fun t => D.upper (E.path i.val t),D.continuous_upper.comp
      ((E.continuous_path _).comp continuous_subtypeVal)⟩,ha.symm,hb.symm⟩
  refine ⟨a,b,fun h => ne (D.upper_inj l.1 r.1 (ha.symm.trans ((congrArg p.mark h).trans hb))),
    P,fun s t e => Subtype.ext (p.simple E ne s.property t.property e),?_,?_⟩
  · ext z
    refine ⟨fun ⟨t,e⟩ => ⟨_,⟨_,t.property,rfl⟩,e⟩,?_⟩
    rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩; exact ⟨⟨t,ht⟩,rfl⟩
  rintro j ⟨x,h,e⟩
  have endAt : x ∈ p.ends := ⟨E.closed_sub _ h,by rw [mem_preimage,e]; exact (p.mark_iff.mp (mem_range_self j)).1⟩
  obtain ⟨k,rfl⟩ := hit_tip E (i := i) h (.inr endAt)
  cases k
  · exact .inl (p.mark_inj (e.symm.trans ha.symm))
  exact .inr (p.mark_inj (e.symm.trans hb.symm))

namespace Caps
variable (C : Caps p)

lemma turn {a b} (ne : a ≠ b) (eq : post p a = post p b) :
    ∃ P : Path (p.mark a) (p.mark b), Injective P ∧ range P = range (C.ray a) ∪ range (C.ray b) := by
  have x := (C.edge a).rev
  rw [eq] at x
  obtain ⟨P,_,ip,_,_,p₀⟩ := x
  obtain ⟨Q,_,iq,_,_,q⟩ := C.edge b
  have m : range P ∩ range Q = {C.pole (post p b)} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨P.target_mem_range,Q.source_mem_range⟩)
    rw [p₀,q]
    rintro _ ⟨⟨s,rfl⟩,t,e⟩
    rw [← e,show t = 0 from by_contra fun n => ne (C.distinct e n).symm,C.zero]; rfl
  exact ⟨_,Path.injective_trans ip iq m,by rw [Path.trans_range,p₀,q]⟩

theorem chord (no : p.size.crossings = 0) (one : p.h = 1) (many : 2 < p.size.ends) :
    ∃ A : Plot.Seam, C.Free E A ∧ ∀ b, (C.cutSize E A b).windows = 1 ∧ 0 < (C.cutSize E A b).ends := by
  let _ := E.finite.to_subtype
  have num := p.handshaking E
  obtain ⟨k,hk⟩ := (ncard_pos (s := p.bars E)).mp (by omega)
  let i : p.bars E := ⟨k,hk⟩
  have uniq (j : Fin p.h) (m : Fin p.h) : j = m := Fin.ext (by omega)
  obtain ⟨a,b,ne,P,ip,atP,only⟩ := strand_path E no i
  obtain ⟨Q,iq,atQ⟩ := C.turn ne (uniq _ _)
  have meet (x) (xp : x ∈ p.U) (xq : x ∈ range Q) : x = p.mark a ∨ x = p.mark b :=
    (atQ.subset xq).imp (fun h => C.inner h xp) (fun h => C.inner h xp)
  have ink (x) (h : x ∈ p.U) (m : x ∈ range P ∪ range Q) : x ∈ strand E i := by
    rcases m with u|u
    · exact atP.subset u
    rcases meet x h u with rfl|rfl
    · exact atP.subset P.source_mem_range
    exact atP.subset P.target_mem_range
  have same : range P ∩ range Q = {p.mark a,p.mark b} := subset_antisymm
    (fun x m => meet x (strand_part E i (atP.subset m.1)).1 m.2)
    (pair_subset_iff.mpr ⟨⟨P.source_mem_range,Q.source_mem_range⟩,P.target_mem_range,Q.target_mem_range⟩)
  have j := isJordanCurve_range_union_range_of_inter_eq_pair ip iq same
  obtain ⟨d,nd⟩ : ∃ d, p.mark d ∉ range P ∪ range Q := by
    by_contra! all
    have sub : univ ⊆ ({a,b} : Set (Fin p.size.ends)) := fun x _ => only _ (ink _ (mark_in x) (all x))
    have le := ncard_le_ncard sub
    rw [ncard_univ,Nat.card_fin,ncard_pair ne] at le
    exact many.not_ge le
  obtain ⟨V,U,h,hd⟩ := Plot.shores j nd
  let A : Plot.Seam := ⟨_,fun t => if t then V else U,j,
    ⟨h.right,h.left,h.second,h.first,h.apart.symm,by change _ ⊆ U ∪ V; rw [union_comm U]; exact h.full⟩⟩
  have spoke (c) (e : c = a ∨ c = b) : (C.rods E).L (.inr c) ⊆ A.J := by
    refine Subset.trans ?_ subset_union_right
    rw [atQ]
    rcases e with rfl|rfl
    · exact subset_union_left
    exact subset_union_right
  have free : C.Free E A := by
    rintro (⟨l,m⟩|c)
    · rcases eq_or_ne l i with rfl|diff
      · exact .inl ((rod_part E _ _).trans (atP.symm.subset.trans subset_union_left))
      exact .inr fun x u => (diff (strand_unique E no (rod_part E l m u.1)
        (ink _ (rib_sub E (l,m) u.1) u.2))).elim
    by_cases e : c = a ∨ c = b
    · exact .inl (spoke c e)
    right
    rintro _ ⟨⟨t,rfl⟩,m⟩
    by_cases z : t = 0
    · rw [z,C.zero]; exact mem_range_self _
    rcases m with l|l
    · have w := atP.subset l
      have r := C.inner (mem_range_self t) (strand_part E _ w).1 (i := c)
      exact (e (only _ (r ▸ w))).elim
    rcases atQ.subset l with ⟨s,r⟩|⟨s,r⟩
    · exact (e (.inl (C.distinct r.symm z))).elim
    exact (e (.inr (C.distinct r.symm z))).elim
  refine ⟨A,free,fun t => ⟨?_,?_⟩⟩
  · have empty : C.pole ⁻¹' A.side t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c m
      exact (A.reg t).off m (show C.pole c ∈ A.J by
        rw [uniq c (post p a)]; exact spoke a (.inl rfl) (C.edge a).ends_mem.1)
    simp [cutSize,empty]
  have pos : (C.claimed E A t).Nonempty := by
    cases t
    · exact ⟨d,C.assigned E A (C.free E free).1 d hd⟩
    refine ⟨a,iff_of_false ?_ (by decide)⟩
    obtain ⟨x,hx⟩ := (C.rods E).middle_nonempty (.inr a)
    exact fun s => A.shores.left.off (s hx) (spoke a (.inl rfl) hx.1)
  exact ((ncard_pos (toFinite _)).mpr pos).trans_le (Nat.le_add_right _ _)

#print axioms chord

end Caps
end Diao.Material
end
