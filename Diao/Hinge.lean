module

public import Diao.Badge

/-!
The annulus at a hinge of the flat model has a fixed parametrization.
It is the same for every choice of the output profiles of the fan, even
on the open intervals between adjacent marks.
-/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao

open Rack Gate

variable {D w : ℝ} {R k : ℕ} {B : Rack R k D} {P : Ledger R k}
  {V : ∀ a, Window (P.count a)}

namespace Rack

variable (B P) (a : P.Socket)

def reference : Fan B P (B.mouth P) := (Fan.exists_of_size fun _ => le_rfl).some

def hinge (x : Label (P.count a)) (u : Depth) : B.Foot P a :=
  (((B.reference P).bijective_read a u).2 x).choose

theorem hinge_read (x u) : (B.reference P).read a (B.hinge P a x u) u = x :=
  (((B.reference P).bijective_read a u).2 x).choose_spec

theorem hinge_eq (x u) : B.shell P ((B.hinge P a x u).val,u) =
    B.frame P a (atLevel ((B.mouth P a).patch.map (x,u)) 0) := by
  rw [← (B.reference P).attached,B.hinge_read]
  exact congrArg (B.frame P a) (((B.reference P).tube a).at_entry _ _)

theorem hinge_continuous : Continuous (uncurry (B.hinge P a)) := by
  let f (z : Cuff (P.count a)) := ((B.hinge P a z.1 z.2).val,z.2)
  have h : Continuous f := by
    rw [(B.bilateral P).isEmbedding.continuous_iff]
    have e : B.shell P ∘ f = fun z => B.frame P a (atLevel ((B.mouth P a).patch.map z) 0) :=
      funext fun z => B.hinge_eq P a z.1 z.2
    rw [e]; exact (B.frame P a).continuous.comp (by unfold atLevel; fun_prop)
  exact h.fst.subtype_mk _

theorem hinge_coordinates : ∃ e : Cuff (P.count a) ≃ₜ B.Foot P a × Depth,
    (∀ z, e z = (B.hinge P a z.1 z.2,z.2)) ∧
    ∀ x, (e (x,center)).1.val.val ∈ B.skeleton P ↔ x ∈ range label := by
  let T := B.reference P
  refine ⟨⟨⟨fun z => (B.hinge P a z.1 z.2,z.2),fun z => (T.read a z.1 z.2,z.2),
    fun z => Prod.ext (B.hinge_read P a z.1 z.2) rfl,
    fun z => Prod.ext ((T.bijective_read a z.2).1 (B.hinge_read P a _ z.2)) rfl⟩,
    (B.hinge_continuous P a).prodMk continuous_snd,
    (T.continuous_read a).prodMk continuous_snd⟩,fun _ => rfl,?_⟩
  intro x
  exact (T.read_mark a (B.hinge P a x center)).symm.trans (by rw [hinge_read])

end Rack

namespace Fan

variable (T : Fan B P V) (size : ∀ a, (V a).S ≤ L R) (a : P.Socket)

theorem read_hinge (x u) : T.read a (B.hinge P a x u) u = x := by
  have h : T.arm a (x,u,0) = B.shell P ((B.hinge P a x u).val,u) := by
    rw [B.hinge_eq]; exact congrArg (B.frame P a) ((T.tube a).at_entry x u)
  exact (Prod.mk.inj ((T.arm_embedded a).injective ((T.attached a _ u).trans h.symm))).1

theorem hinge_out (x u) : T.rig.sew (B.lip P a (B.hinge P a x u),u) =
    put D (L R) (T.edge size a).g ((T.edge size a).point x u) 0 := by
  change T.arm a (T.read a (B.hinge P a x u) u,u,1) = _
  rw [T.read_hinge,T.end_eq size]

lemma profile (x : Cuff (P.count a)) : (T.edge size a).panel.map x =
    readPlane (door P a) ((V a).patch.map x) :=
  congrArg (readPlane _) ((T.tube a).at_exit x.1 x.2)

end Fan

namespace Stand

variable {I X : Type} [TopologicalSpace X] (S : Stand D w I X)

def flag (g : I → Gate) (same : ∀ i, (S.port i).g = g i) : Stand D w I X where
  port i := {S.port i with g := g i}
  rim := S.rim
  ink := S.ink
  paint := S.paint
  emb := S.emb
  inside := S.inside
  pipes := S.pipes
  fit i u := by
    change _ = range (fun x => put D w (g i) ((S.port i).point x u) 0)
    rw [← same]; exact S.fit i u
  hits i j := by
    change put D w (g i) ((S.port i).point (label j) center) 0 ∈ _
    rw [← same]; exact S.hits i j
  near t q z l lo hi hit := by
    obtain ⟨i,e,j,h⟩ := S.near t q z l lo hi hit
    exact ⟨i,(same i).symm.trans e,j,h⟩

theorem flag_eq (g same) : S.flag g same = S := by
  have h : g = fun i => (S.port i).g := funext fun i => (same i).symm
  subst g; rfl

theorem last_at (i : I) (x : Label (S.port i).n) (u : Depth) (p : S.socket (S.port i).g)
    (hit : S.paint (p,u) = put D w (S.port i).g ((S.port i).point x u) 0) :
    S.last i x u = (Flanges.collar S.socket (S.port i).g p 1,u) := by
  have e : S.pin i x u = p := Subtype.ext
    (Prod.mk.inj (S.emb.injective ((S.hit_pin i x u).trans hit.symm))).1
  rw [last,e]

end Stand

#print axioms Rack.hinge_coordinates
#print axioms Fan.hinge_out
#print axioms Fan.profile
#print axioms Stand.last_at

end Diao
end
