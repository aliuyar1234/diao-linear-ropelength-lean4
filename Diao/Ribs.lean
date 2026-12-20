module

public import Diao.Thirds
public import Diao.Darts

/-! The retained part of the shadow is a finite simple drawing. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao
open Surgery (Sphere)

namespace Diagram.Edges

variable {D : Diagram} {T : Set Space} (E : D.Edges T)

lemma point_eq {i j : Index D T} {s t} (eq : E.point i s = E.point j t) :
    i.1 = j.1 ∧ time i.2 s = time j.2 t ∨
    (time i.2 s = 0 ∨ time i.2 s = 1) ∧ (time j.2 t = 0 ∨ time j.2 t = 1) := by
  have test (k u) : time k u ∈ Ioo (0:ℝ) 1 ∨ time k u = 0 ∨ time k u = 1 := by
    obtain ⟨a,b⟩ := valid k u
    exact or_iff_not_imp_right.mpr fun h => ⟨a.lt_of_ne (fun e => h (.inl e.symm)),
      b.lt_of_ne (fun e => h (.inr e))⟩
  rcases test i.2 s with a|a
  · exact .inl (E.loc_eq a (valid j.2 t) eq)
  rcases test j.2 t with b|b
  · have e := E.loc_eq (i := j.1) (j := i.1) b (valid i.2 s) eq.symm
    exact .inl ⟨e.1.symm,e.2.symm⟩
  exact .inr ⟨a,b⟩

theorem point_pair : Injective fun i => s(E.point i 0,E.point i 1) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have h := (Sym2.eq_iff.mp eq).imp (fun k => And.intro (E.point_eq k.1) (E.point_eq k.2))
    (fun k => And.intro (E.point_eq k.1) (E.point_eq k.2))
  fin_cases a <;> fin_cases b <;> norm_num [time] at h <;> simpa using h

theorem thirds_cover (i : D.sites T) : D.upper '' E.closedEdge i =
    ⋃ j, range (E.point (i,j)) := by
  ext z
  constructor
  · rintro ⟨_,⟨t,u,rfl⟩,rfl⟩
    have step (j : Fin 3) (l : j.val ≤ 3*t) (r : 3*t ≤ (j.val:ℝ)+1) :
        D.upper (E.path i t) ∈ ⋃ j, range (E.point (i,j)) := by
      refine mem_iUnion.mpr ⟨j,⟨3*t-j.val,by constructor <;> linarith⟩,?_⟩
      change E.loc i ((j.val + (3*t-j.val))/3) = E.loc i t
      congr 1; ring
    rcases le_total (3*t) 1 with h|h
    · exact step 0 (by norm_num; linarith [u.1]) (by simpa)
    rcases le_total (3*t) 2 with k|k
    · exact step 1 (by simpa) (by norm_num; linarith)
    exact step 2 (by simpa) (by norm_num; linarith [u.2])
  intro m
  obtain ⟨j,t,rfl⟩ := mem_iUnion.mp m
  exact ⟨_,⟨_,valid j t,rfl⟩,rfl⟩

end Diagram.Edges

namespace Material
open Diagram.Edges

variable {D : Diagram} {g : D.Guard} (p : Material g) (E : D.Edges p.ends)

abbrev Rib := p.bars E × Fin 3

def addr (i : p.Rib E) : Index D p.ends := (i.1.val,i.2)

lemma addr_inj : Injective (p.addr E) := fun _ _ e => Prod.ext
  (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2

def knotPoint (u : Bool × p.Rib E) := E.point (p.addr E u.2) (if u.1 then 1 else 0)

lemma rib_finite : Finite (p.Rib E) := by
  let _ := E.finite.to_subtype
  unfold Rib; infer_instance

def ribs : Plot.Strings (p.Rib E) where
  X := range (p.knotPoint E)
  fin := by let _ := p.rib_finite E; exact finite_range _
  a i := E.point (p.addr E i) 0
  b i := E.point (p.addr E i) 1
  L i := range (E.point (p.addr E i))
  arcs i := E.third _
  start i := ⟨(false,i),rfl⟩
  stop i := ⟨(true,i),rfl⟩
  pins := by
    rintro i z ⟨⟨b,j⟩,e⟩ ⟨t,rfl⟩
    rcases eq_or_lt_of_le (bot_le : (0:unitInterval) ≤ t) with rfl|a
    · exact .inl rfl
    rcases eq_or_lt_of_le (le_top : t ≤ (1:unitInterval)) with rfl|c
    · exact .inr rfl
    obtain rfl := p.addr_inj E (E.unique_third (i := p.addr E i) (j := p.addr E j)
      (t := if b then 1 else 0) ⟨a,c⟩ e.symm)
    cases b
    · exact .inl e.symm
    exact .inr e.symm
  apart := by
    rintro i j _ ⟨s,rfl⟩ ⟨t,e⟩ miss
    have k : s ∈ Ioo (0:unitInterval) 1 :=
      ⟨lt_of_le_of_ne bot_le (by rintro rfl; exact miss ⟨(false,i),rfl⟩),
       lt_of_le_of_ne le_top (by rintro rfl; exact miss ⟨(true,i),rfl⟩)⟩
    exact p.addr_inj E (E.unique_third k e.symm)
  pairs := E.point_pair.comp (p.addr_inj E)

theorem ribs_cover : (⋃ i, (p.ribs E).L i) = p.U ∩ D.upper '' D.knot := by
  rw [← p.face E,Diagram.Edges.portion]
  ext z
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,k⟩ := mem_iUnion.mp h
    exact image_mono (subset_iUnion₂ i.val i.property)
      ((E.thirds_cover i.val).symm.subset (mem_iUnion.mpr ⟨j,k⟩))
  rintro ⟨_,h,rfl⟩
  obtain ⟨i,hi,u⟩ := mem_iUnion₂.mp h
  obtain ⟨j,k⟩ := mem_iUnion.mp ((E.thirds_cover i).subset (mem_image_of_mem _ u))
  exact mem_iUnion.mpr ⟨(⟨i,hi⟩,j),k⟩

theorem ribs_small : (p.ribs E).X.ncard ≤ 3*(4*p.size.crossings+p.size.ends) := by
  let _ := p.rib_finite E
  change (range (p.knotPoint E)).ncard ≤ _
  rw [← image_univ]
  refine (ncard_image_le finite_univ).trans ?_
  rw [ncard_univ,Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    Rib,Nat.card_prod,Nat.card_coe_set_eq,Nat.card_fin,← p.handshaking E]
  exact le_of_eq (by ring)

#print axioms ribs
#print axioms ribs_cover
#print axioms ribs_small

end Material
end Diao
end
