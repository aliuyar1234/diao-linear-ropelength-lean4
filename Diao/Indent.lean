module

public import Diao.Layers

/-!
On the unwarped diagram the intrinsic collars are particularly simple:
slide the two end planes and the tops of the square towers inwards by
the same amount. The auxiliary rulers fix a neighborhood of every bend.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Rack

variable {R k : ℕ} {D u : ℝ} (B : Rack R k D) (P : Ledger R k)

include B in
def endsX : Ruler (L R) where
  pos := B.size
  plus := {D}
  minus := {-D}
  right := singleton_nonempty _
  left := singleton_nonempty _
  gap := by rintro _ rfl _ rfl; exact le_trans (by linarith [B.size,B.room]) (le_abs_self _)

include B in
def capsZ : Ruler (L R) where
  pos := B.size
  plus := {100*L R}
  minus := {D}
  right := singleton_nonempty _
  left := singleton_nonempty _
  gap := by rintro _ rfl _ rfl; exact le_trans (by linarith [B.size,B.room]) (neg_le_abs _)

def indent (p : Space) (u : ℝ) : Space := !₂[B.endsX.slide u (p 0),p 1,B.capsZ.slide u (p 2)]

theorem indent_cont : Continuous (uncurry B.indent) := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact B.endsX.continuous.comp (continuous_snd.prodMk ((PiLp.continuous_apply 2 _ _).comp continuous_fst))
  · exact (PiLp.continuous_apply 2 _ _).comp continuous_fst
  exact B.capsZ.continuous.comp (continuous_snd.prodMk ((PiLp.continuous_apply 2 _ _).comp continuous_fst))

theorem indent_bij (hu : |u| ≤ L R/32) : Bijective fun p => B.indent p u := by
  constructor
  · intro p q h
    ext i; fin_cases i
    exacts [(B.endsX.strict hu).injective (congrArg (· 0) h),congrArg (· 1) h,
      (B.capsZ.strict hu).injective (congrArg (· 2) h)]
  intro q
  obtain ⟨x,hx⟩ := B.endsX.onto u (q 0)
  obtain ⟨z,hz⟩ := B.capsZ.onto u (q 2)
  refine ⟨!₂[x,q 1,z],?_⟩
  ext i; fin_cases i; exacts [hx,rfl,hz]

lemma indentX {x : ℝ} (h : |x| ≤ L R) (u) : B.endsX.slide u x = x := by
  apply B.endsX.fixed
  · intro y hy; rw [show y = D from hy]
    exact le_trans (by linarith [(abs_le.mp h).2,B.size,B.room]) (neg_le_abs _)
  rintro _ rfl; exact le_trans (by linarith [(abs_le.mp h).1,B.size,B.room]) (le_abs_self _)

lemma indentZ {z : ℝ} (h : z ≤ 0) (u) : B.capsZ.slide u z = z := by
  apply B.capsZ.fixed
  · rintro _ rfl; exact le_trans (by linarith [B.size]) (neg_le_abs _)
  intro y hy; rw [show y = D from hy]
  exact le_trans (by linarith [B.size,B.room]) (neg_le_abs _)

lemma foot_iff (hu : |u| ≤ L R/32) (p : Space) (j) :
    (L R ≤ B.footDist j (B.indent p u) ↔ L R ≤ B.footDist j p) ∧
    (B.footDist j (B.indent p u) = L R ↔ B.footDist j p = L R) := by
  have v := ticks_iff (c := 0) (r := L R) (s := L R) (B.endsX.strict hu)
    (B.indentX (by simp [abs_of_pos B.size]) _) (B.indentX (by simp [abs_of_pos B.size]) _) (p 0)
  simp only [sub_zero] at v
  simp only [footDist,le_antisymm_iff,Prod.norm_def,Real.norm_eq_abs,max_le_iff,le_max_iff,
    show B.indent p u 0 = B.endsX.slide u (p 0) from rfl,show B.indent p u 1 = p 1 from rfl,v.1,v.2,
    and_self]

lemma floor_iff (hu : |u| ≤ L R/32) (p : Space) :
    floorDist D (B.indent p u) = D ↔ floorDist D p = D := by
  rcases le_or_gt (p 2) 0 with h|h
  · simp only [floorDist,show B.indent p u 1 = p 1 from rfl,
      show B.indent p u 2 = p 2 from B.indentZ h u]
  have z : 0 < B.indent p u 2 := (B.indentZ le_rfl u).symm.trans_lt (B.capsZ.strict hu h)
  exact iff_of_false (by linarith [z_le D (B.indent p u)]) (by linarith [z_le D p])

def inset (D : ℝ) (R : ℕ) (p : Space) := max (|p 0|-D) (p 2-100*L R)

def reduced (u : ℝ) := {p : Space | p ∈ B.skin P 0 ∧ inset D R p ≤ u}

lemma skin_inset {p : Space} (m : p ∈ B.skin P 0) : inset D R p ≤ 0 := by
  rw [inset,max_le_iff,sub_nonpos,sub_nonpos]
  rcases m with ⟨x,h,_⟩|⟨_,z,j,_,h⟩
  · exact ⟨x,by linarith [z_le D p,B.size]⟩
  exact ⟨by linarith [B.x_le j p,B.size,B.room],z⟩

lemma reduced_iff (hu : |u| ≤ L R/32) (lo : u ≤ 0) (p : Space) :
    p ∈ B.reduced P u ↔
      (|p 0| ≤ D+u ∧ floorDist D p = D ∧ (p 2 = 0 → ∀ j, P.split j = true → L R ≤ B.footDist j p)) ∨
      0 ≤ p 2 ∧ p 2 ≤ 100*L R+u ∧ ∃ j, P.split j = true ∧ B.footDist j p = L R := by
  simp only [reduced,skin,plate,wall,mem_ofPred_eq,mem_union,add_zero,inset,max_le_iff]
  constructor
  · rintro ⟨(⟨_,f,m⟩|⟨e,_,j,h,v⟩),a,b⟩
    · exact .inl ⟨by linarith,f,m⟩
    exact .inr ⟨e,by linarith,j,h,v⟩
  rintro (⟨x,f,m⟩|⟨e,z,j,h,v⟩)
  · exact ⟨.inl ⟨by linarith,f,m⟩,by linarith,by linarith [z_le D p,B.size,(abs_le.mp hu).1]⟩
  exact ⟨.inr ⟨e,by linarith,j,h,v⟩,by linarith [B.x_le j p,B.size,B.room,(abs_le.mp hu).1],
    by linarith⟩

lemma indent_ends (hu : |u| ≤ L R/32) (p : Space) :
    (|B.indent p u 0| ≤ D+u ↔ |p 0| ≤ D) ∧ (D+u ≤ |B.indent p u 0| ↔ D ≤ |p 0|) := by
  have x := ticks_iff (c := 0) (r := D) (s := D+u) (B.endsX.strict hu)
    (by rw [zero_sub,B.endsX.sub (mem_singleton _)]; ring)
    (by rw [zero_add,zero_add,B.endsX.add (mem_singleton _)]) (p 0)
  simp only [sub_zero] at x; exact x

lemma indent_skin (hu : |u| ≤ L R/32) (lo : u ≤ 0) (p : Space) :
    B.indent p u ∈ B.reduced P u ↔ p ∈ B.skin P 0 := by
  have z := B.capsZ.strict hu
  have top := z.le_iff_le (a := p 2) (b := 100*L R)
  rw [B.capsZ.add (mem_singleton _)] at top
  have h := z.le_iff_le (a := 0) (b := p 2)
  have e := z.injective.eq_iff (a := p 2) (b := 0)
  rw [B.indentZ le_rfl] at h e
  rw [B.reduced_iff P hu lo]
  simp only [skin,plate,wall,mem_union,mem_ofPred_eq,add_zero,(B.indent_ends hu p).1,
    B.floor_iff hu,fun j => (B.foot_iff hu p j).1,fun j => (B.foot_iff hu p j).2,
    show B.indent p u 2 = B.capsZ.slide u (p 2) from rfl,h,e,top]

#print axioms indent_skin

end Diao.Rack
end
