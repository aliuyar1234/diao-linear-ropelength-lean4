module

public import Diao.Entry

/-!
The two banks of an arc in a closed drawing. The width may tend to
zero arbitrarily fast at a vertex. In particular no angle or smoothness
assumption on the other edges is needed.
-/

@[expose] public section

open Set Function Topology Metric

noncomputable section
namespace Diao.Plot

open Surgery (Sphere)
open Diagram (Grid)

structure Bank (S L : Set Sphere) (x : Sphere) (U : Set Sphere) : Prop where
  con : IsConnected U
  off : U ⊆ Sᶜ
  land : Entry U x
  limit : L ⊆ closure U

namespace Edge

variable {x y : Sphere} {S L : Set Sphere}

theorem ends_mem (e : Edge x y L) : x ∈ L ∧ y ∈ L := by
  obtain ⟨a,_,_,_,_,rfl⟩ := e
  exact ⟨a.source_mem_range,a.target_mem_range⟩

theorem closed (e : Edge x y L) : IsClosed L := by
  obtain ⟨a,_,_,_,_,rfl⟩ := e
  exact (isCompact_range a.continuous).isClosed

theorem inner (e : Edge x y L) : (L \ {x,y}).Nonempty := by
  obtain ⟨a,_,i,_,_,rfl⟩ := e
  obtain ⟨t,h,k⟩ := exists_between (zero_lt_one : (0:unitInterval) < 1)
  exact ⟨a t,mem_range_self _,fun b => b.elim (fun z => h.ne' (i (z.trans a.source.symm)))
    (fun z => k.ne (i (z.trans a.target.symm)))⟩

private lemma plane_bank {f : Grid → Sphere} (emb : IsOpenEmbedding f)
    {r : ℝ → ℝ} (cr : Continuous r) (zero : r 0 = 0) (d : ℝ) :
    let b (p : Grid) := f (p.1,d*(p.2*r p.1))
    let U := b '' (Ioo 0 1 ×ˢ Ioo 0 1)
    IsConnected U ∧ Access U (f (0,0)) ∧ range (f ∘ base) ⊆ closure U := by
  intro b U
  have cb : Continuous b := emb.continuous.comp (by fun_prop)
  have c := isConnected_Ioo (zero_lt_one : (0:ℝ) < 1)
  refine ⟨(c.prod c).image _ cb.continuousOn,?_,?_⟩
  · let a : Path (f (0,0)) (b (1/2,1/2)) :=
      ⟨⟨fun t => b (t.val/2,1/2),cb.comp (by fun_prop)⟩,by simp [b,zero],rfl⟩
    have leg (t : unitInterval) (h : 0 < t) : a t ∈ U := by
      have hp : (0:ℝ) < t.val := h
      exact ⟨(t.val/2,1/2),⟨⟨by linarith,by linarith [t.property.2]⟩,by constructor <;> norm_num⟩,rfl⟩
    refine ⟨_,leg 1 zero_lt_one,.inr ⟨a,?_,?_⟩⟩
    · intro s t h
      exact Subtype.ext ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp
        (Prod.mk.inj (emb.injective h)).1)
    rintro _ ⟨t,rfl⟩
    rcases eq_or_lt_of_le (bot_le : (0:unitInterval) ≤ t) with rfl|lt
    · exact .inl a.source
    exact .inr (leg t lt)
  rintro _ ⟨t,rfl⟩
  apply image_closure_subset_closure_image cb
  rw [closure_prod_eq,closure_Ioo zero_ne_one]
  exact ⟨(t,0),⟨t.property,⟨le_rfl,zero_le_one⟩⟩,by simp [base,b]⟩

theorem banks (e : Edge x y L) (sub : L ⊆ S) (h : IsClosed (S \ (L \ {x,y}))) :
    ∃ A B, Bank S L x A ∧ Bank S L x B ∧ ∀ z ∈ L \ {x,y}, L ∪ (A ∪ B) ∈ 𝓝 z := by
  obtain ⟨f,emb,rfl,rfl,rfl⟩ := e.chart
  let M := range (f ∘ base)
  let H := f ⁻¹' (S \ (M \ {f (0,0),f (1,0)}))
  have closed : IsClosed H := h.preimage emb.continuous
  have mem : ((0,0) : Grid) ∈ H := ⟨sub e.ends_mem.1,fun l => l.2 (.inl rfl)⟩
  let r (t : ℝ) := infDist (t,0) H
  have cr : Continuous r := (continuous_infDist_pt H).comp (by fun_prop)
  have zero : r 0 = 0 := infDist_zero_of_mem mem
  have pos (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < r t := by
    rw [show r t = _ from rfl,← closed.notMem_iff_infDist_pos ⟨_,mem⟩]
    refine fun g => g.2 ⟨⟨⟨t,ht.1.le,ht.2.le⟩,rfl⟩,?_⟩
    rintro (a|a)
    · exact ht.1.ne' (Prod.mk.inj (emb.injective a)).1
    exact ht.2.ne (Prod.mk.inj (emb.injective a)).1
  let area (d : ℝ) := (fun p : Grid => f (p.1,d*(p.2*r p.1))) '' (Ioo 0 1 ×ˢ Ioo 0 1)
  have dis : Disjoint (area 1) (area (-1)) := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨s,a⟩,⟨hs,ha⟩,rfl⟩ ⟨⟨t,b⟩,⟨ht,hb⟩,eq⟩
    have m := (Prod.mk.inj (emb.injective eq)).2
    exact (ne_of_lt (lt_trans (mul_neg_of_neg_of_pos (neg_lt_zero.mpr one_pos)
      (mul_pos hb.1 (pos t ht))) (mul_pos one_pos (mul_pos ha.1 (pos s hs))))) m
  have off (d : ℝ) (hd : |d| = 1) : area d ⊆ Sᶜ := by
    rintro _ ⟨⟨s,a⟩,⟨hs,ha⟩,rfl⟩ inside
    have hr := mul_pos ha.1 (pos s hs)
    have abs : |d*(a*r s)| = a*r s := by rw [abs_mul,hd,one_mul,abs_of_pos hr]
    have bad : (s,d*(a*r s)) ∈ H := by
      refine ⟨inside,fun z => ?_⟩
      obtain ⟨t,m⟩ := z.1
      have eq : 0 = d*(a*r s) := (Prod.mk.inj (emb.injective m)).2
      rw [← eq,abs_zero] at abs
      exact hr.ne abs
    have dist : r s ≤ dist (s,0) (s,d*(a*r s)) := infDist_le_dist_of_mem bad
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,zero_sub,abs_neg,abs,
      max_eq_right hr.le] at dist
    exact (not_lt.mpr dist) (mul_lt_of_lt_one_left (pos _ hs) ha.2)
  have make (d k : ℝ) (hd : |d| = 1) (hk : |k| = 1) (diff : Disjoint (area d) (area k)) :
      Bank S M (f (0,0)) (area d) := by
    obtain ⟨con,a,l⟩ := plane_bank emb cr zero d
    have b := (plane_bank emb cr zero k).2.1
    refine ⟨con,off d hd,⟨_,Subset.rfl,a,b.mono ?_⟩,l⟩
    rintro z hz (rfl|inA)
    · exact off k hk hz (sub e.ends_mem.1)
    exact disjoint_left.mp diff inA hz
  refine ⟨_,_,make 1 (-1) (by simp) (by simp) dis,make (-1) 1 (by simp) (by simp) dis.symm,?_⟩
  rintro _ ⟨⟨t,rfl⟩,ne⟩
  have ht : t.val ∈ Ioo (0:ℝ) 1 := by
    exact ⟨lt_of_le_of_ne t.property.1 (fun h => ne (.inl (by rw [show t = 0 from Subtype.ext h.symm]; rfl))),
      lt_of_le_of_ne t.property.2 (fun h => ne (.inr (by rw [show t = 1 from Subtype.ext h]; rfl)))⟩
  let T := {p : Grid | p.1 ∈ Ioo 0 1 ∧ |p.2| < r p.1}
  have o : IsOpen T := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_snd.abs (cr.comp continuous_fst))
  have m : base t ∈ T := ⟨ht,by simpa [base] using pos _ ht⟩
  apply Filter.mem_of_superset ((emb.isOpenMap _ o).mem_nhds (mem_image_of_mem f m))
  rintro _ ⟨⟨s,a⟩,⟨hs,ha⟩,rfl⟩
  have hr := pos _ hs
  have step (d : ℝ) (eq : a = d*|a|) (ne : a ≠ 0) : f (s,a) ∈ area d := by
    exact ⟨(s,|a|/r s),⟨hs,div_pos (abs_pos.mpr ne) hr,(div_lt_one hr).mpr ha⟩,
      by simp only [div_mul_cancel₀ _ hr.ne',← eq]⟩
  rcases lt_trichotomy 0 a with p|rfl|p
  · exact .inr (.inl (step 1 (by rw [one_mul,abs_of_pos p]) p.ne'))
  · exact .inl ⟨⟨s,hs.1.le,hs.2.le⟩,rfl⟩
  exact .inr (.inr (step (-1) (by rw [abs_of_neg p,neg_one_mul,neg_neg]) p.ne))

#print axioms banks

end Edge
end Diao.Plot
end
