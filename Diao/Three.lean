module

public import Diao.Clocks
public import Diao.Unroll
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
Three sample points suffice to test the direction of the entire boundary
map. They need not be marked. The distinction matters for rims with at
most two marks. Correct all remaining parametrization errors simultaneously
in the collars, with the diagram fixed as a set.
-/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao

open Rack
open Belt (period)

variable {X : Type} {n : ℕ} {f g : Label n → X}

def Likewise (f g : Label n → X) : Prop :=
  ∃ a b c p q r : ℝ, a < b ∧ b < c ∧ c < a+period n ∧ p < q ∧ q < r ∧ r < p+period n ∧
    f a = g p ∧ f b = g q ∧ f c = g r

namespace Likewise

lemma refl (f : Label n → X) : Likewise f f := by
  have := Belt.pos n
  exact ⟨0,period n/3,period n/2,0,period n/3,period n/2,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,rfl,rfl,rfl⟩

lemma symm (h : Likewise f g) : Likewise g f := by
  obtain ⟨a,b,c,p,q,r,l,m,z,s,t,u,i,j,k⟩ := h
  exact ⟨p,q,r,a,b,c,s,t,u,l,m,z,i.symm,j.symm,k.symm⟩

private lemma mod {x y : ℝ} : (x : Label n) = y ↔ ∃ i : ℤ, x + i*period n = y := by
  rw [eq_comm,← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  exact exists_congr fun i => by rw [zsmul_eq_mul,eq_sub_iff_add_eq,add_comm]

private theorem increasing (w : Label n ≃ₜ Label n) (h : Likewise f g) (inj : Injective g)
    (acts : ∀ x, g (w x) = f x) (fixed : ∀ i, f (label i) = g (label i)) :
    Sense true (0 : Fin (n+1)) (w.prodCongr (Homeomorph.refl _)) := by
  refine ⟨fun _ => rfl,fun i => Prod.ext ?_ rfl,?_⟩
  · rw [Stamp.order,Window.index_zero]
    exact inj ((acts _).trans (fixed i))
  let _ : Fact (0 < period n) := ⟨Belt.pos n⟩
  obtain ⟨F,cont,eq⟩ := AddCircle.exists_continuous_lift w.continuous
  rcases AddCircle.strictMono_or_strictAnti_of_lift (φ := w) cont eq with ⟨inc,lap⟩|⟨dec,lap⟩
  · let l : Dial n (period n) := ⟨Belt.pos n,F,cont,inc.strictMonoOn _,by simpa using lap 0⟩
    let r : Dial n (period n) := ⟨Belt.pos n,id,continuous_id,strictMono_id.strictMonoOn _,
      (zero_add _).symm⟩
    refine ⟨period n,l,r,fun x _ y _ u => ?_⟩
    change (w x,u) = ((y : Label n),u) ↔ ∃ i : ℤ, F x + i*period n = y
    rw [Prod.mk.injEq,and_iff_left rfl,eq,mod]
  obtain ⟨a,b,c,p,q,r,ab,bc,ca,pq,qr,rp,at_a,at_b,at_c⟩ := h
  have act (x y : ℝ) (e : f x = g y) : (F x : Label n) = y :=
    (eq _).symm.trans (inj ((acts _).trans e))
  obtain ⟨k,hk⟩ := mod.mp (act a p at_a)
  have inner (x y : ℝ) (e : f x = g y) (ax : a < x) (xa : x < a+period n)
      (py : p < y) (yp : y < p+period n) : F x + (k+1:ℤ)*period n = y := by
    have lo := dec xa
    rw [lap] at lo
    refine AddCircle.injOn_coe_Ico (period n) p ?_ ⟨py.le,yp⟩
      ((mod.mpr ⟨k+1,rfl⟩).symm.trans (act x y e))
    push_cast
    constructor <;> linarith [dec ax]
  have l := inner b q at_b ab (bc.trans ca) pq (qr.trans rp)
  have m := inner c r at_c (ab.trans bc) ca (pq.trans qr) rp
  exfalso; linarith [dec bc]

theorem motion [TopologicalSpace X] (h : Likewise f g) (ef : IsEmbedding f) (eg : IsEmbedding g)
    (same : range f = range g) (fixed : ∀ i, f (label i) = g (label i)) :
    ∃ m : C(unitInterval × Label n,Label n), (∀ t, Bijective fun x => m (t,x)) ∧
      (∀ x, m (0,x) = x) ∧ (∀ t i, m (t,label i) = label i) ∧ ∀ x, g (m (1,x)) = f x := by
  let w := (ef.toHomeomorph.trans (Homeomorph.setCongr same)).trans eg.toHomeomorph.symm
  have acts (x) : g (w x) = f x :=
    congrArg Subtype.val (eg.toHomeomorph.apply_symm_apply (Homeomorph.setCongr same (ef.toHomeomorph x)))
  have base : Sense true (0 : Fin (n+1)) ((Homeomorph.refl (Label n)).prodCongr (Homeomorph.refl _)) :=
    increasing _ (refl g) eg.injective (fun _ => rfl) (fun _ => rfl)
  obtain ⟨m,bij,zero,one,marks⟩ := (increasing w h eg.injective acts fixed).slide base
  exact ⟨m,bij,zero,marks,fun x => (congrArg g (Prod.mk.inj (one x center)).1).trans (acts _)⟩

#print axioms motion

end Likewise
end Diao
end
