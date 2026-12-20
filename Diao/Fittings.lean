module

public import Diao.Fan

/-!
Recover the circle coordinate of each point of an entire seam in the
flat model. This includes gaps, both signs of depth and empty windows.
The reparametrization is continuous jointly, not only at each depth.
-/

@[expose] public section

open Set hiding center
open Function Topology

noncomputable section
namespace Diao

variable {R k : ℕ} {D : ℝ} {B : Rack R k D} {P : Ledger R k}

namespace Rack

variable (B P)

abbrev Foot (a : P.Socket) := {p : B.skin P 0 // (p:Space) ∈ B.seat P a}

lemma closed_seat (a : P.Socket) : IsClosed (B.seat P a) := by
  cases a with
  | inl b => exact isClosed_eq (by fun_prop) continuous_const
  | inr j =>
    exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)

theorem compact_foot (a : P.Socket) : CompactSpace (B.Foot P a) := by
  let _ : CompactSpace (B.skin P 0) := isCompact_iff_compactSpace.mp (B.compact P)
  exact isCompact_iff_compactSpace.mp ((B.closed_seat P a).preimage
    (continuous_subtypeVal (p := fun p => p ∈ B.skin P 0))).isCompact

private lemma unique_slot (j i : Fin k) (y : ℝ) (w : |y-B.site i| ≤ 2*L R) :
    |y-B.site j| ≤ 2*L R ↔ i = j := by
  refine ⟨fun h => ?_,by rintro rfl; exact w⟩
  by_contra ne
  have g := abs_sub_le (B.site i) y (B.site j)
  rw [abs_sub_comm (B.site i) y] at g
  linarith only [g,w,h,B.far ne,B.size]

lemma aligned (a : P.Socket) (p : B.skin P 0) (u : Depth) :
    B.shell P (p,u) ∈ B.seat P a ↔ (p:Space) ∈ B.seat P a := by
  have hu := B.thin u
  cases a with
  | inl b =>
    have far : 2*L R ≤ |signed b D| := by rw [abs_signed]; linarith [B.room,B.size,le_abs_self D]
    have e := (B.monotoneX ((B.expand u p) 1)).injective.eq_iff
      (a := B.xs.slide u (p.val 0)) (b := signed b D)
    rw [Warp.fixedX B.size far] at e
    have h := (B.xs.strict hu).injective.eq_iff (a := p.val 0) (b := signed b D)
    rw [B.expandX _ far] at h
    exact e.trans h
  | inr j =>
    have e := (B.monotoneZ ((B.expand u p) 1)).injective.eq_iff
      (a := B.zs.slide u (p.val 2)) (b := 100*L R)
    rw [B.staysH] at e
    have h := (B.zs.strict hu).injective.eq_iff (a := p.val 2) (b := 100*L R)
    rw [B.expandZ] at h
    refine (and_congr_left' (e.trans h)).trans (and_congr_right fun z => ?_)
    rcases p.property with f|⟨_,_,i,_,f⟩
    · linarith [z_le D p.val,f.2.1,B.size]
    rw [add_zero] at f
    have g := (B.expand_foot hu i p).2.mpr f
    have s : |B.expand u p 1-B.site i| ≤ 2*L R := by
      linarith only [B.y_le i (B.expand u p),g,B.size,(abs_le.mp hu).2]
    have r : |p.val 1-B.site i| ≤ 2*L R := by linarith only [B.y_le i p,f,B.size]
    exact (B.unique_slot j i _ s).trans (B.unique_slot j i _ r).symm

end Rack

namespace Fan

open Rack

variable {V : ∀ a, Window (P.count a)} (T : Fan B P V) (a : P.Socket)

theorem at_foot (p : B.Foot P a) (u : Depth) :
    ∃ x, T.arm a (x,u,0) = B.shell P (p.val,u) := by
  change B.shell P (p.val,u) ∈ range (fun x => T.arm a (x,u,0))
  rw [T.on_seat,← B.shell_image]
  exact ⟨mem_range_self _,(B.aligned P a p.val u).mpr p.property⟩

def read (p : B.Foot P a) (u : Depth) := (T.at_foot a p u).choose

theorem attached (p : B.Foot P a) (u : Depth) :
    T.arm a (T.read a p u,u,0) = B.shell P (p.val,u) := (T.at_foot a p u).choose_spec

theorem continuous_read : Continuous (uncurry (T.read a)) := by
  let f (p : B.Foot P a × Depth) := (T.read a p.1 p.2,p.2,(0:unitInterval))
  have c : Continuous f := by
    rw [(T.arm_embedded a).isEmbedding.continuous_iff]
    have e : T.arm a ∘ f = B.shell P ∘ Prod.map Subtype.val id := funext fun p => T.attached a _ _
    rw [e]
    exact (B.bilateral P).continuous.comp (continuous_subtypeVal.prodMap continuous_id)
  exact c.fst

theorem bijective_read (u : Depth) : Bijective (fun p => T.read a p u) := by
  constructor
  · intro p q e
    dsimp only at e
    have f := T.attached a p u
    rw [e,T.attached] at f
    exact Subtype.ext (Prod.mk.inj ((B.bilateral P).injective f.symm)).1
  intro x
  obtain ⟨p,hp⟩ := (T.on_seat a u).subset (mem_range_self x)
  rw [← B.shell_image] at p
  obtain ⟨q,e⟩ := p
  dsimp only at e
  let y : B.Foot P a := ⟨q,(B.aligned P a _ u).mp (e.symm ▸ hp)⟩
  exact ⟨y,(Prod.mk.inj ((T.arm_embedded a).injective ((T.attached a y u).trans e))).1⟩

theorem read_mark (p : B.Foot P a) :
    T.read a p center ∈ range label ↔ p.val.val ∈ B.skeleton P := by
  have eq : T.arm a (T.read a p center,center,0) = B.warp p.val.val :=
    (T.attached a p center).trans (congrArg B.warp (B.expand_zero _))
  have start (i) := ((T.tube a).marks (B.frame P a) i).1
  constructor
  · rintro ⟨i,hi⟩
    rw [← hi] at eq
    obtain ⟨q,hq,e⟩ := B.faces_marked P a i
    exact B.homeomorph.injective (e.trans ((start i).symm.trans eq)) ▸ hq
  intro h
  have atSeat : B.warp p.val.val ∈ B.reach P a := T.arm_reach a ⟨_,eq⟩
  obtain ⟨i,t,hi,e⟩ := B.straight_back P a _ ⟨_,h,rfl⟩ _ atSeat (by simp)
  obtain ⟨q,z,_,⟨lo,_⟩,f⟩ := atSeat
  have same := (B.frame P a).injective (e.symm.trans f)
  have hz : t = z := congrArg (fun w : Space => w 2) same
  have ht : t = 0 := by linarith
  rw [ht] at e
  exact ⟨i,(Prod.mk.inj ((T.arm_embedded a).injective
    ((start i).trans (e.symm.trans eq.symm)))).1⟩

#print axioms continuous_read
#print axioms bijective_read
#print axioms read_mark

end Fan
end Diao
end
