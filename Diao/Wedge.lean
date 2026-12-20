module

public import Diao.Web

/-! A triangle foliated by rays from one corner. Subdividing its
opposite edge at any finite set of points gives a web of convex cells. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Paint.Wedge
open Diagram (Grid)

def cell (a b : ℝ) := {p : Grid | p.1 ≤ 1 ∧ a*p.1 ≤ p.2 ∧ p.2 ≤ b*p.1}
def M := cell (-1) 1
def ray (s t : ℝ) : Grid := (t,s*t)

variable {a b s t : ℝ} {p : Grid}

lemma interior_iff : p ∈ interior (cell a b) ↔ p.1 < 1 ∧ a*p.1 < p.2 ∧ p.2 < b*p.1 := by
  constructor
  · intro h
    have x : p.1 ∈ interior ((fun u => (u,p.2)) ⁻¹' cell a b) :=
      preimage_interior_subset_interior_preimage (continuous_id.prodMk continuous_const) h
    have y : p.2 ∈ interior ((fun u => (p.1,u)) ⁻¹' cell a b) :=
      preimage_interior_subset_interior_preimage (continuous_const.prodMk continuous_id) h
    have l := interior_mono (t := Iic (1:ℝ)) (by exact fun _ j => j.1) x
    have m := interior_mono (t := Ici (a*p.1)) (by exact fun _ j => j.2.1) y
    have r := interior_mono (t := Iic (b*p.1)) (by exact fun _ j => j.2.2) y
    rw [interior_Iic] at l r; rw [interior_Ici] at m
    exact ⟨l,m,r⟩
  exact fun h => interior_maximal (s := cell a b) (t := {q : Grid | q.1 < 1 ∧ a*q.1 < q.2 ∧ q.2 < b*q.1})
    (fun _ w => ⟨w.1.le,w.2.1.le,w.2.2.le⟩)
    ((isOpen_lt continuous_fst continuous_const).and
      ((isOpen_lt (continuous_const.mul continuous_fst) continuous_snd).and
      (isOpen_lt continuous_snd (continuous_const.mul continuous_fst)))) h

lemma solid (lt : a < b) : (interior (cell a b)).Nonempty := by
  refine ⟨(1/2,(a+b)/4),interior_iff.mpr ?_⟩
  dsimp; constructor <;> [norm_num; constructor <;> linarith]

lemma convex (a b) : Convex ℝ (cell a b) := by
  rintro x ⟨u,v,w⟩ y ⟨h,k,j⟩ c d hc hd eq
  simp only [cell,mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact ⟨by nlinarith,by linarith [mul_le_mul_of_nonneg_left v hc,mul_le_mul_of_nonneg_left k hd],
    by linarith [mul_le_mul_of_nonneg_left w hc,mul_le_mul_of_nonneg_left j hd]⟩

lemma coords (lt : a < b) (h : p ∈ cell a b) : ∃ s ∈ Icc a b, ∃ t ∈ Icc (0:ℝ) 1, p = ray s t := by
  obtain ⟨u,v,w⟩ := h
  have nonneg : 0 ≤ p.1 := by nlinarith
  rcases nonneg.eq_or_lt with e|e
  · exact ⟨a,left_mem_Icc.mpr lt.le,_,⟨nonneg,u⟩,Prod.ext rfl (by
      change p.2 = a*p.1; rw [← e] at v w ⊢; linarith)⟩
  exact ⟨p.2/p.1,⟨(le_div_iff₀ e).mpr v,(div_le_iff₀ e).mpr w⟩,_,⟨nonneg,u⟩,
    Prod.ext rfl (div_mul_cancel₀ _ e.ne').symm⟩

lemma on_ray (m : s ∈ Icc a b) (h : t ∈ Icc (0:ℝ) 1) : ray s t ∈ cell a b :=
  ⟨h.2,mul_le_mul_of_nonneg_right m.1 h.1,mul_le_mul_of_nonneg_right m.2 h.1⟩

lemma compact (lt : a < b) : IsCompact (cell a b) := by
  have e : (fun p : Grid => ray p.1 p.2) '' (Icc a b ×ˢ Icc 0 1) = cell a b := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨_,h,rfl⟩; exact on_ray h.1 h.2
    intro p h
    obtain ⟨u,v,x,y,rfl⟩ := coords lt h
    exact ⟨(u,x),⟨v,y⟩,rfl⟩
  rw [← e]
  exact (isCompact_Icc.prod isCompact_Icc).image (by unfold ray; fun_prop)

lemma border (lt : a < b) : p ∈ frontier (cell a b) ↔ p ∈ cell a b ∧
    (p.1 = 1 ∨ p.2 = a*p.1 ∨ p.2 = b*p.1) := by
  rw [(compact lt).isClosed.frontier_eq,mem_sdiff,interior_iff]
  exact and_congr_right fun ⟨l,m,r⟩ => by grind

structure Nodes where
  T : Set ℝ
  fin : T.Finite
  lo : -1 ∈ T
  hi : 1 ∈ T
  sub : T ⊆ Icc (-1) 1

namespace Nodes
variable (d : Nodes)

def net := {p : Grid | p.1 = 1 ∨ ∃ s ∈ d.T, p.2 = s*p.1}

def gap := {z : d.T × d.T | z.1.val < z.2.val ∧ ∀ s ∈ d.T, s ≤ z.1.val ∨ z.2.val ≤ s}

instance : Finite d.gap := by let _ := d.fin.to_subtype; unfold gap; infer_instance

def piece (i : d.gap) := cell i.val.1.val i.val.2.val

lemma locate (m : s ∈ Icc (-1:ℝ) 1) : ∃ i : d.gap, s ∈ Icc i.val.1.val i.val.2.val := by
  by_cases h : s = 1
  · obtain ⟨a,⟨t,lt⟩,ma⟩ := (d.fin.inter_of_left (Iio 1)).isCompact.exists_isMaxOn
      ⟨-1,d.lo,by norm_num⟩ continuousOn_id
    refine ⟨⟨(⟨a,t⟩,⟨1,d.hi⟩),lt,fun u hu => or_iff_not_imp_right.mpr fun w =>
      ma ⟨hu,lt_of_not_ge w⟩⟩,h.symm ▸ right_mem_Icc.mpr (le_of_lt lt)⟩
  obtain ⟨b,⟨u,r⟩,mb⟩ := (d.fin.inter_of_left (Ioi s)).isCompact.exists_isMinOn
    ⟨1,d.hi,m.2.lt_of_ne h⟩ continuousOn_id
  obtain ⟨a,⟨t,l⟩,ma⟩ := (d.fin.inter_of_left (Iic s)).isCompact.exists_isMaxOn
    ⟨-1,d.lo,m.1⟩ continuousOn_id
  refine ⟨⟨(⟨a,t⟩,⟨b,u⟩),lt_of_le_of_lt l r,fun v hv => ?_⟩,l,le_of_lt r⟩
  exact (le_or_gt v s).imp (fun n => ma ⟨hv,n⟩) (fun n => mb ⟨hv,n⟩)

lemma frame : frontier M ⊆ d.net := by
  intro p h
  rcases ((border (by norm_num : (-1:ℝ) < 1)).mp h).2 with e|e|e
  · exact .inl e
  · exact .inr ⟨_,d.lo,e⟩
  exact .inr ⟨_,d.hi,e⟩

lemma above (i : d.gap) : d.piece i ⊆ M := by
  intro p h
  obtain ⟨u,v,t,w,rfl⟩ := coords i.property.1 h
  exact on_ray (Icc_subset_Icc (d.sub i.val.1.property).1 (d.sub i.val.2.property).2 v) w

lemma bare (i : d.gap) (u : p ∈ interior (d.piece i)) :
    0 < p.1 ∧ p.2 / p.1 ∈ Ioo i.val.1.val i.val.2.val := by
  obtain ⟨_,l,r⟩ := interior_iff.mp u
  have pos : 0 < p.1 := by nlinarith [i.property.1]
  exact ⟨pos,(lt_div_iff₀ pos).mpr l,(div_lt_iff₀ pos).mpr r⟩

lemma border_piece (i : d.gap) : d.net ∩ d.piece i = frontier (d.piece i) := by
  refine subset_antisymm ?_ ?_
  · intro x h
    refine ⟨subset_closure h.2,fun u => ?_⟩
    obtain ⟨pos,l,r⟩ := d.bare i u
    rcases h.1 with eq|⟨s,t,e⟩
    · exact (interior_iff.mp u).1.ne eq
    rw [e,mul_div_cancel_right₀ _ pos.ne'] at l r
    exact (i.property.2 _ t).elim l.not_ge r.not_ge
  intro x h
  obtain ⟨m,e⟩ := (border i.property.1).mp h
  exact ⟨e.imp_right (fun w => w.elim (fun k => ⟨_,i.val.1.property,k⟩)
    (fun k => ⟨_,i.val.2.property,k⟩)),m⟩

theorem web : Web M (d.net ∩ M) d.piece := by
  have lt : (-1:ℝ) < 1 := by norm_num
  have test (i : d.gap) (s : ℝ) : ray s 1 ∈ frontier (d.piece i) ↔ s ∈ Icc i.val.1.val i.val.2.val := by
    rw [piece,border i.property.1]; simp [cell,ray]
  refine ⟨compact lt,solid lt,subset_inter d.frame (compact lt).isClosed.frontier_subset,?_,
    fun i => .of_convex (compact i.property.1) (convex _ _) (solid i.property.1),?_,?_,?_,?_⟩
  · refine subset_antisymm (iUnion_subset d.above) ?_
    intro x m
    obtain ⟨s,hs,t,ht,rfl⟩ := coords lt m
    obtain ⟨i,hi⟩ := d.locate hs
    exact mem_iUnion.mpr ⟨i,on_ray hi ht⟩
  · intro i
    rw [inter_assoc,inter_eq_self_of_subset_right (d.above i),d.border_piece]
  · rintro i j ne x ⟨u,v⟩
    refine ⟨by_contra fun h => ?_,d.above i u⟩
    have bare (i : d.gap) (m : x ∈ d.piece i) : x.2/x.1 ∈ Ioo i.val.1.val i.val.2.val :=
      (d.bare i (by_contra fun n => h (((d.border_piece i).symm.subset ⟨subset_closure m,n⟩).1))).2
    obtain ⟨a,b⟩ := bare i u; obtain ⟨c,k⟩ := bare j v
    apply ne; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · exact le_antisymm ((j.property.2 _ i.val.1.property).resolve_right (a.trans k).not_ge)
        ((i.property.2 _ j.val.1.property).resolve_right (c.trans b).not_ge)
    exact le_antisymm ((i.property.2 _ j.val.2.property).resolve_left (a.trans k).not_ge)
      ((j.property.2 _ i.val.2.property).resolve_left (c.trans b).not_ge)
  · intro i j e
    change frontier (d.piece i) = frontier (d.piece j) at e
    have eq : Icc i.val.1.val i.val.2.val = Icc j.val.1.val j.val.2.val := by
      ext s; rw [← test,← test,e]
    have ij := Icc_subset_Icc_iff i.property.1.le |>.mp eq.subset
    have ji := Icc_subset_Icc_iff j.property.1.le |>.mp eq.symm.subset
    exact Subtype.ext (Prod.ext (Subtype.ext (ji.1.antisymm ij.1)) (Subtype.ext (ij.2.antisymm ji.2)))
  rintro i x ⟨⟨m,h⟩,out⟩
  rcases m with e|⟨s,t,eq⟩
  · exact ⟨{x},singleton_subset_iff.mpr ⟨⟨.inl e,h⟩,out⟩,rfl,isPreconnected_singleton,
      x,rfl,(border lt).mpr ⟨h,.inl e⟩⟩
  have pos : 0 < x.1 := by
    have m : -1*x.1 ≤ x.2 ∧ x.2 ≤ 1*x.1 := h.2
    exact lt_of_le_of_ne (by linarith [m.1,m.2]) (fun z => out ((d.border_piece i).subset
      ⟨.inr ⟨s,t,eq⟩,h.1,by rw [eq,← z]; simp,by rw [eq,← z]; simp⟩))
  have sub : ray s '' Icc x.1 1 ⊆ (d.net ∩ M) \ frontier (d.piece i) := by
    rintro _ ⟨u,⟨a,b⟩,rfl⟩
    refine ⟨⟨.inr ⟨_,t,rfl⟩,on_ray (d.sub t) ⟨pos.le.trans a,b⟩⟩,fun n => out ?_⟩
    obtain ⟨_,_,l,r⟩ := (d.border_piece i).symm.subset n
    have m : s ∈ Icc i.val.1.val i.val.2.val := ⟨le_of_mul_le_mul_right l (pos.trans_le a),
      le_of_mul_le_mul_right r (pos.trans_le a)⟩
    exact (d.border_piece i).subset ⟨.inr ⟨_,t,eq⟩,h.1,
      by rw [eq]; exact mul_le_mul_of_nonneg_right m.1 pos.le,
      by rw [eq]; exact mul_le_mul_of_nonneg_right m.2 pos.le⟩
  have endpt := right_mem_Icc.mpr h.1
  exact ⟨_,sub,⟨_,left_mem_Icc.mpr h.1,Prod.ext rfl eq.symm⟩,
    isPreconnected_Icc.image _ (by unfold ray; fun_prop),_,mem_image_of_mem _ endpt,
    (border lt).mpr ⟨on_ray (d.sub t) (right_mem_Icc.mpr zero_le_one),.inl rfl⟩⟩

#print axioms web

end Nodes
end Diao.Paint.Wedge
end
