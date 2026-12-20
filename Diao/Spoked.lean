module

public import Diao.Quarters

/-! Two concentric circles joined by a finite star. The spare spoke
lets the unused part of the inner circle escape to the outside rim. -/

@[expose] public section

open Function Set Topology Metric

noncomputable section
namespace Diao.Paint.Division
open Diagram (Grid)
open Plot (Phase DialSquare)

variable {Z : Set Phase} (d : Division Z) (u : DialSquare)

abbrev M := closedBall (0:Grid) 2
abbrev hub := closedBall (0:Grid) 1

def piece : Option d.Index → Set Grid
  | none => hub
  | some i => d.sector u i

lemma one : (1:ℝ) ∈ band := left_mem_Icc.mpr (by norm_num)
lemma two : (2:ℝ) ∈ band := right_mem_Icc.mpr (by norm_num)

lemma near (z) : P u 1 z ∈ net u Z := (net_iff u one).mpr (.inl rfl)
lemma far (z) : P u 2 z ∈ net u Z := (net_iff u two).mpr (.inr (.inl rfl))
lemma rim (z) : P u 2 z ∈ frontier M := by
  rw [frontier_closedBall _ (by norm_num)]; exact mem_sphere_zero_iff_norm.mpr (radius u two_pos z)

lemma part : net u Z ⊆ M := by
  rintro _ ⟨r,h,z,rfl,_⟩; exact mem_closedBall_zero_iff.mpr ((radius u (pos h) z).trans_le h.2)

lemma hub_iff {r} {z} (h : r ∈ band) : P u r z ∈ hub ↔ r = 1 := by
  rw [mem_closedBall_zero_iff,radius u (pos h)]
  exact ⟨fun k => k.antisymm h.1,Eq.le⟩

lemma hub_border : net u Z ∩ hub = frontier hub := by
  rw [frontier_closedBall _ one_ne_zero]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨r,h,z,rfl,_⟩,m⟩
    exact mem_sphere_zero_iff_norm.mpr ((radius u (pos h) z).trans ((hub_iff u h).mp m))
  intro p h
  obtain ⟨z,rfl⟩ := angle u one_pos (mem_sphere_zero_iff_norm.mp h)
  exact ⟨near u z,sphere_subset_closedBall h⟩

lemma hub_meet (i) : hub ∩ d.sector u i ⊆ net u Z := by
  rintro _ ⟨h,⟨r,t⟩,k,rfl⟩
  obtain rfl : r = 1 := (hub_iff u k.1).mp h
  exact near u _

lemma border (i) : net u Z ∩ d.piece u i = frontier (d.piece u i) := by
  cases i with
  | none => exact hub_border u
  | some i => exact (d.cell u i).2

lemma distinct : Injective (fun i => frontier (d.piece u i)) := by
  have only (i j) (e : frontier (d.piece u (some i)) = frontier (d.piece u j)) : some i = j := by
    obtain ⟨t,h⟩ := nonempty_Ioo.mpr (d.lt i)
    have a : (t : Phase) ∈ d.face i := ⟨_,Ioo_subset_Icc_self h,rfl⟩
    have w : P u 2 t ∈ d.piece u j := by
      rw [← d.border,← d.border] at e
      exact (e.subset ⟨far u _,(d.sector_iff u i two).mpr a⟩).2
    cases j with
    | none => have := (hub_iff u two).mp w; norm_num at this
    | some j =>
      refine congrArg some (d.unique i j _ a ((d.sector_iff u j two).mp w) ?_)
      rw [d.ends i t (Ioo_subset_Icc_self h)]; exact not_or.mpr ⟨h.1.ne',h.2.ne⟩
  rintro (_|i) j e
  · cases j with
    | none => rfl
    | some j => exact (only j none e.symm).symm
  exact only i j e

lemma escape (i) (x) (h : x ∈ net u Z \ frontier (d.piece u i)) :
    ∃ A ⊆ net u Z \ frontier (d.piece u i), x ∈ A ∧ IsPreconnected A ∧ (A ∩ frontier M).Nonempty := by
  rw [← d.border,sdiff_self_inter]
  rw [← d.border,sdiff_self_inter] at h
  obtain ⟨⟨r,k,z,rfl,m⟩,off⟩ := h
  by_cases e : r = 2
  · subst r; exact ⟨_,singleton_subset_iff.mpr ⟨far u _,off⟩,rfl,isPreconnected_singleton,_,rfl,rim u z⟩
  cases i with
  | none =>
    have ne := mt (hub_iff u k).mpr off
    have hz := (m.resolve_left ne).resolve_left e
    refine ⟨(fun t => P u t z) '' Icc r 2,?_,⟨r,left_mem_Icc.mpr k.2,rfl⟩,
      isPreconnected_Icc.image _ (by unfold P; fun_prop),_,⟨2,right_mem_Icc.mpr k.2,rfl⟩,rim u z⟩
    rintro _ ⟨t,l,rfl⟩
    have a : t ∈ band := ⟨k.1.trans l.1,l.2⟩
    exact ⟨(net_iff u a).mpr (.inr (.inr hz)),fun v => ne (le_antisymm
      (l.1.trans_eq ((hub_iff u a).mp v)) k.1)⟩
  | some i =>
    have n : z ∉ d.face i := mt (d.sector_iff u i k).mpr off
    obtain ⟨y,f,b,c⟩ : ∃ y ∈ Z, y ∉ d.face i ∧ (r = 1 ∨ y = z) := by
      rcases m with m|m
      · obtain ⟨y,a,v⟩ := d.spare i; exact ⟨y,a,v,.inl m⟩
      exact ⟨z,m.resolve_left e,n,.inr rfl⟩
    let A := P u 1 '' (d.face i)ᶜ
    let B := (fun t => P u t y) '' band
    refine ⟨A ∪ B,union_subset ?_ ?_,?_,IsPreconnected.union (P u 1 y) ⟨y,b,rfl⟩ ⟨1,one,rfl⟩
      ((arc_out (d.lt i)).image _ (by unfold P; fun_prop))
      (isPreconnected_Icc.image _ (by unfold P; fun_prop)),_,.inr ⟨2,two,rfl⟩,rim u y⟩
    · rintro _ ⟨w,o,rfl⟩; exact ⟨near u _,mt (d.sector_iff u i one).mp o⟩
    · rintro _ ⟨t,l,rfl⟩; exact ⟨(net_iff u l).mpr (.inr (.inr f)),mt (d.sector_iff u i l).mp b⟩
    rcases c with rfl|rfl
    · exact .inl ⟨_,n,rfl⟩
    exact .inr ⟨_,k,rfl⟩

theorem web : Web M (net u Z) (d.piece u) := by
  refine ⟨isCompact_closedBall _ _,?_,?_,?_,?_,d.border u,?_,d.distinct u,d.escape u⟩
  · rw [interior_closedBall _ (by norm_num)]; exact nonempty_ball.mpr two_pos
  · rw [frontier_closedBall _ (by norm_num)]
    intro p h
    obtain ⟨z,rfl⟩ := angle u two_pos (mem_sphere_zero_iff_norm.mp h)
    exact far u z
  · refine subset_antisymm (iUnion_subset ?_) ?_
    · rintro (_|i)
      · exact closedBall_subset_closedBall (by norm_num)
      rintro _ ⟨x,h,rfl⟩
      exact mem_closedBall_zero_iff.mpr ((radius u (pos h.1) _).trans_le h.1.2)
    intro x h
    rcases le_total ‖x‖ 1 with l|l
    · exact mem_iUnion.mpr ⟨none,mem_closedBall_zero_iff.mpr l⟩
    have m : ‖x‖ ∈ band := ⟨l,mem_closedBall_zero_iff.mp h⟩
    obtain ⟨z,e⟩ := angle u (pos m) rfl
    obtain ⟨i,k⟩ := d.cover z
    exact mem_iUnion.mpr ⟨some i,(congrArg (· ∈ d.sector u i) e).mp ((d.sector_iff u i m).mpr k)⟩
  · rintro (_|i)
    · exact .of_convex (isCompact_closedBall _ _) (convex_closedBall _ _)
        (by rw [piece,interior_closedBall _ one_ne_zero]; exact nonempty_ball.mpr one_pos)
    exact (d.cell u i).1
  rintro (_|i) (_|j) ne
  · exact (ne rfl).elim
  · exact d.hub_meet u j
  · rw [inter_comm]; exact d.hub_meet u i
  rintro _ ⟨⟨x,h,rfl⟩,m⟩
  exact (net_iff u h.1).mpr (.inr (.inr (by_contra fun n => ne (congrArg some
    (d.unique i j _ ⟨_,h.2,rfl⟩ ((d.sector_iff u j h.1).mp m) n)))))

#print axioms web

end Diao.Paint.Division
end
