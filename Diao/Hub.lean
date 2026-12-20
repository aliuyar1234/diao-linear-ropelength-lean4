module

public import Diao.Fittings
public import Diao.Flanges

/-!
One closed embedding of the full central hub, with all converters.
The domain and its marked subset are obtained by attaching straight
abstract collars to the *flat* plate with its towers and return panel.
Neither depends on the windows requested at the outer ends.
-/

@[expose] public section

open Set hiding center
open Function Topology

noncomputable section
namespace Diao

variable {R k : ℕ} {D : ℝ} {B : Rack R k D} {P : Ledger R k} {V : ∀ a, Window (P.count a)}

namespace Rack

variable (B P)

abbrev feet (a : P.Socket) : Set (B.skin P 0) := {x | x.val ∈ B.seat P a}

abbrev Hub := Flanges.Surface (B.feet P)

def drawing : Set (B.Hub P) := Flanges.extend (B.feet P) {p | p.val ∈ B.skeleton P}

def lip (a : P.Socket) (p : B.Foot P a) := Flanges.collar (B.feet P) a p 1

end Rack

open Rack

namespace Fan

variable (T : Fan B P V)

def run (a : P.Socket) : C((B.Foot P a × unitInterval) × Depth,Space) where
  toFun x := T.arm a (T.read a x.1.1 x.2,x.2,x.1.2)
  continuous_toFun := (T.arm_embedded a).continuous.comp
    (((T.continuous_read a).comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      (continuous_snd.prodMk continuous_fst.snd))

def rig : Flanges.Mount (B.feet P) where
  block := ⟨_,(B.bilateral P).continuous⟩
  tail := T.run
  core := (B.bilateral P).injective
  straight a := by
    rintro ⟨⟨p,t⟩,u⟩ ⟨⟨q,s⟩,v⟩ e
    change T.arm a (T.read a p u,u,t) = T.arm a (T.read a q v,v,s) at e
    obtain ⟨eq,d⟩ := Prod.mk.inj ((T.arm_embedded a).injective e)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
    exact Prod.ext (Prod.ext ((T.bijective_read a u).1 eq) rfl) rfl
  join := T.attached
  stop a p t u h := by
    obtain ⟨⟨q,v⟩,eq⟩ := h
    refine ((T.arm_meets a (T.read a p u) u t v).mp ?_).1
    rw [← B.shell_image]
    exact ⟨q,eq⟩
  separate a b ne p q e := by
    have d := T.arm_gap a b ne (T.read a p.1.1 p.2,p.2,p.1.2) (T.read b q.1.1 q.2,q.2,q.1.2)
    exact zero_lt_one.not_ge (d.trans_eq (dist_eq_zero.mpr e))

theorem embedded : IsClosedEmbedding T.rig.sew := by
  let _ : CompactSpace (B.skin P 0) := isCompact_iff_compactSpace.mp (B.compact P)
  let _ : ∀ a, CompactSpace (B.feet P a) := B.compact_foot P
  exact T.rig.embedded

theorem lip_section (a : P.Socket) (u : Depth) :
    range (fun p => T.rig.sew (B.lip P a p,u)) =
      (fun q => B.frame P a (atLevel q (10*(B.mouth P a).S))) '' (V a).face.sectionAt u := by
  rw [← T.outer]
  exact (T.bijective_read a u).2.range_comp (fun x => T.arm a (x,u,1))

theorem lip_mark (a : P.Socket) (i : Fin (P.count a)) : ∃ p : B.Foot P a,
    B.warp p.val.val = B.frame P a (atLevel ((B.mouth P a).points i) 0) ∧
    T.rig.sew (B.lip P a p,center) = B.frame P a (atLevel ((V a).points i) (10*(B.mouth P a).S)) := by
  obtain ⟨p,e⟩ := (T.bijective_read a center).2 (label i)
  dsimp only at e
  have h := T.attached a p center
  rw [e] at h
  obtain ⟨l,r⟩ := (T.tube a).marks (B.frame P a) i
  refine ⟨p,(congrArg B.warp (B.expand_zero p.val)).symm.trans (h.symm.trans l),?_⟩
  change T.arm a (T.read a p center,center,1) = _
  rw [e]; exact r

theorem trace : (fun p => T.rig.sew (p,center)) '' B.drawing P = T.strands := by
  rw [Rack.drawing,Flanges.Mount.trace,strands]
  congr 1
  · rw [B.laid_image]
    ext z
    have eq (p : B.skin P 0) : T.rig.block (p,center) = B.warp p.val := congrArg B.warp (B.expand_zero p)
    constructor
    · rintro ⟨p,hp,rfl⟩; exact ⟨p.val,hp,(eq _).symm⟩
    rintro ⟨p,hp,rfl⟩; exact ⟨⟨p,B.carries P hp⟩,hp,eq _⟩
  apply iUnion_congr
  intro a
  ext z
  constructor
  · rintro ⟨⟨p,t⟩,hp,rfl⟩
    obtain ⟨i,hi⟩ := (T.read_mark a p).mpr hp
    exact ⟨(T.read a p center,center,t),mem_iUnion.mpr ⟨i,t,by rw [hi]⟩,rfl⟩
  rintro ⟨q,hq,rfl⟩
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hq
  obtain ⟨p,hp⟩ := (T.bijective_read a center).2 (label i)
  refine ⟨(p,t),(T.read_mark a p).mp ⟨i,hp.symm⟩,?_⟩
  exact congrArg (fun x => T.arm a (x,center,t)) hp

theorem contained : range T.rig.sew ⊆ range (B.shell P) ∪ ⋃ a, B.reach P a := by
  rw [T.rig.range_sew]
  refine union_subset_union (Subset.refl _) (iUnion_mono fun a => ?_)
  rintro _ ⟨⟨⟨p,t⟩,u⟩,rfl⟩
  exact T.arm_reach a ⟨(T.read a p u,u,t),rfl⟩

end Fan

/-- The input labels on the two horizontal arms are the lexicographic
slot enumerations. On a tower the order is right-reversed, then left.
`V` can select a different starting gap, profile and scale at each exit. -/
theorem Rack.connector (fits : ∀ a, (V a).S ≤ (B.mouth P a).S) :
    ∃ E : B.Hub P × Depth → Space, IsClosedEmbedding E ∧
      range E ⊆ range (B.shell P) ∪ ⋃ a, B.reach P a ∧
      (∀ p u, E (Flanges.base (B.feet P) p,u) = B.shell P (p,u)) ∧
      (∀ a u, range (fun p => E (B.lip P a p,u)) =
        (fun q => B.frame P a (atLevel q (10*(B.mouth P a).S))) '' (V a).face.sectionAt u) ∧
      (∀ a i, ∃ p : B.Foot P a, B.warp p.val.val = B.frame P a (atLevel ((B.mouth P a).points i) 0) ∧
        E (B.lip P a p,center) = B.frame P a (atLevel ((V a).points i) (10*(B.mouth P a).S))) ∧
      Pipes ((fun p => E (p,center)) '' B.drawing P) := by
  obtain ⟨T⟩ := Fan.exists_of_size fits
  exact ⟨_,T.embedded,T.contained,fun _ _ => rfl,T.lip_section,T.lip_mark,by rw [T.trace]; exact T.pipes⟩

#print axioms Fan.embedded
#print axioms Fan.trace
#print axioms Rack.connector

end Diao
end
