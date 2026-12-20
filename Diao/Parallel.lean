module

public import Diao.Route

/-! The closed disks left on removing a thin open annulus. We keep
the two circles and their exterior neighborhoods in the same chart. -/

@[expose] public section

open Set Function Topology Filter

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)

variable {A : Seam} {z : Sphere}

lemma Seam.either (A : Seam) {b} (off : z ∉ A.J) (d : z ∉ A.side (!b)) : z ∈ A.side b := by
  cases b
  · exact (A.all off).resolve_right d
  exact (A.all off).resolve_left d

lemma Seam.region (A : Seam) (b) : interior (A.side (!b))ᶜ = A.side b := by
  rw [interior_compl]
  refine subset_antisymm (fun _ h => A.either (fun m => h (frontier_subset_closure
    (((A.reg _).all A.jordan).symm.subset m))) (fun m => h (subset_closure m))) ?_
  intro x hx k
  exact (A.reg _).off hx ((A.reg (!b)).surround ⟨k,fun m => A.opposite hx (interior_subset m)⟩)

namespace Equator

variable (B : Equator A)

theorem offset (s : ℝ) : ∃ P : Seam,
    P.J = range (fun y => B.f (s,y)) ∧
    (∀ p b, B.f p ∈ P.side b ↔ 0 < signed b (p.1-s)) ∧
    ∀ x ∉ range B.f, ∀ b, x ∈ A.side b → x ∈ P.side b := by
  let t := (Homeomorph.addRight s).prodCongr (Homeomorph.refl Phase)
  obtain ⟨P,E,e⟩ := of_embedding (B.emb.comp t.isOpenEmbedding)
  have rule (p b) : B.f p ∈ P.side b ↔ 0 < signed b (p.1-s) := by
    have h := E.side (t.symm p) b
    rw [e,comp_apply,t.apply_symm_apply] at h; exact h
  refine ⟨P,?_,rule,fun _ n _ m => B.at_infinity E (r := |s|) ?_ ?_ n m⟩
  · rw [← E.wall,e]; congr 1; funext y; exact congrArg B.f (Prod.ext (zero_add s) rfl)
  · rw [e,t.surjective.range_comp]
  intro p k b h
  rw [rule]; rw [B.side] at h
  cases b
  · change 0 < -p.1 at h
    rw [abs_of_neg (neg_pos.mp h)] at k
    exact neg_pos.mpr (by linarith [(abs_lt.mp k).1])
  change 0 < p.1 at h
  rw [abs_of_pos h] at k
  exact sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) k)

def level (s : ℝ) := (B.offset s).choose

lemma level_zero (s) : (B.level s).J = range (fun y => B.f (s,y)) := (B.offset s).choose_spec.1

lemma level_side (s p b) : B.f p ∈ (B.level s).side b ↔ 0 < signed b (p.1-s) :=
  (B.offset s).choose_spec.2.1 p b

lemma no_chart (s b) (h : z ∉ range B.f) : z ∈ (B.level s).side b ↔ z ∈ A.side b := by
  have old := (B.offset s).choose_spec.2.2 z h
  exact ⟨fun k => A.either (B.misses h) (fun m => (B.level s).opposite k (old _ m)),old _⟩

def beyond (r : ℝ) (b : Bool) := ((B.level (signed b r)).side (!b))ᶜ
def band (r : ℝ) := B.f '' (Icc (-r) r ×ˢ univ)

lemma inside (r b) : interior (B.beyond r b) = (B.level (signed b r)).side b := Seam.region _ _

lemma on_rim (r b) : frontier (B.beyond r b) = range (fun y => B.f (signed b r,y)) := by
  rw [beyond,frontier_compl,((B.level _).reg _).all (B.level _).jordan,B.level_zero]

lemma disk_region (r b) : Paint.Region (B.beyond r b) := by
  refine ⟨((B.level _).reg _).op.isClosed_compl,?_,?_⟩
  · rw [beyond,compl_compl]; exact ((B.level _).reg _).con
  rw [B.inside]; exact ((B.level _).reg _).con.2

lemma further (r b p) : B.f p ∈ interior (B.beyond r b) ↔ r < signed b p.1 := by
  rw [B.inside,B.level_side]; cases b <;> simp [signed]; constructor <;> intro h <;> linarith

lemma past (r b p) : B.f p ∈ B.beyond r b ↔ r ≤ signed b p.1 := by
  rw [beyond,mem_compl_iff,B.level_side]; cases b <;> simp [signed]; constructor <;> intro h <;> linarith

lemma far (r b) (n : z ∉ range B.f) : z ∈ B.beyond r b ↔ z ∈ A.side b := by
  rw [beyond,mem_compl_iff,B.no_chart _ _ n]
  exact ⟨A.either (B.misses n),fun m => A.opposite m⟩

lemma inner_side {r : ℝ} (hr : 0 < r) (b) : B.beyond r b ⊆ A.side b := by
  intro z m
  by_cases k : z ∈ range B.f
  · obtain ⟨p,rfl⟩ := k
    exact (B.side _ _).mpr (hr.trans_le ((B.past _ _ _).mp m))
  exact (B.far _ _ k).mp m

lemma disjoint {r : ℝ} (hr : 0 < r) : Disjoint (B.beyond r false) (B.beyond r true) :=
  A.shores.apart.mono (B.inner_side hr false) (B.inner_side hr true)

lemma narrow (r b) : Disjoint (interior (B.beyond r b)) (B.band r) := by
  rw [disjoint_left]
  rintro _ h ⟨p,⟨⟨a,c⟩,_⟩,rfl⟩
  rw [B.further] at h; cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] at h <;> linarith

lemma covers (r : ℝ) : B.beyond r false ∪ B.beyond r true ∪ B.band r = univ := by
  refine eq_univ_of_forall fun z => ?_
  by_cases k : z ∈ range B.f
  · obtain ⟨p,rfl⟩ := k
    rw [mem_union,mem_union,B.past,B.past]
    by_cases a : r ≤ -p.1
    · exact .inl (.inl a)
    by_cases c : r ≤ p.1
    · exact .inl (.inr c)
    exact .inr ⟨p,⟨⟨by linarith,by linarith⟩,trivial⟩,rfl⟩
  left; rw [mem_union,B.far _ _ k,B.far _ _ k]; exact A.all (B.misses k)

lemma eventual_side {b} (m : z ∈ A.side b) : ∀ᶠ r in 𝓝 (0:ℝ), z ∈ interior (B.beyond r b) := by
  by_cases k : z ∈ range B.f
  · obtain ⟨p,rfl⟩ := k
    simp only [B.further]; exact eventually_lt_nhds ((B.side _ _).mp m)
  exact Eventually.of_forall fun _ => by rw [B.inside,B.no_chart _ _ k]; exact m

#print axioms offset
#print axioms covers

end Equator
end Diao.Plot
end
