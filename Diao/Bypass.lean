module

public import Diao.Dais

/-!
An unsplit window leaves a child, bypasses the central hub on its own
site and enters the upward row. The direction of the turn depends on the
child; it changes the sign of the second coordinate on the top gate.
-/

@[expose] public section

open Set hiding center
open Topology Function

noncomputable section
namespace Diao

open Rack Gate

structure Bypass (D w : ℝ) where
  b : Bool
  y : ℝ
  n : ℕ
  panel : Patch n (2*w)
  site : |y| ∈ Icc (3*D) (4*D)
  large : 1000 ≤ w
  wide : 1000*w ≤ D

namespace Bypass

variable {D w : ℝ} (p : Bypass D w)

abbrev Strip := Label p.n × unitInterval

theorem compact : CompactSpace p.Strip := by
  let _ : Fact (0 < Belt.period p.n) := ⟨Belt.pos _⟩
  unfold Strip Label; infer_instance

def move : Motion := (if p.b then AffineIsometryEquiv.refl ℝ Space else reflectX).trans
  (AffineIsometryEquiv.constVAdd ℝ Space !₂[0,p.y,0])

theorem position (x : Space) : p.move x = !₂[signed p.b (x 0),p.y+x 1,x 2] := by
  unfold move; cases h : p.b <;> ext i <;> fin_cases i
  all_goals first | rfl | exact zero_add _

def paint (x : p.Strip × Depth) := p.move (p.panel.corner (11*D) (110*w) (x.1.1,x.2,x.1.2))

def ink : Set p.Strip := {x | x.1 ∈ range label}

theorem embedded : IsClosedEmbedding p.paint := by
  let m := (Homeomorph.prodAssoc (Label p.n) unitInterval Depth).trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _))
  exact p.move.toHomeomorph.isClosedEmbedding.comp
    ((p.panel.corner_embedded (d := 11*D) (e := 110*w) (by linarith [p.wide,p.large])
      (by linarith [p.large])).comp m.isClosedEmbedding)

theorem pipes : Pipes ((fun x => p.paint (x,center)) '' p.ink) := by
  have eq : (fun x => p.paint (x,center)) '' p.ink =
      p.move '' (p.panel.corner (11*D) (110*w) '' runs p.n) := by
    rw [image_image]
    ext z; constructor
    · rintro ⟨⟨x,t⟩,⟨j,e⟩,rfl⟩
      change label j = x at e; subst x
      exact ⟨(label j,center,t),mem_iUnion.mpr ⟨j,t,rfl⟩,rfl⟩
    rintro ⟨q,hq,rfl⟩
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hq
    exact ⟨(label i,t),⟨i,rfl⟩,rfl⟩
  rw [eq]; exact .rigid _ p.panel.corner_pipes

theorem bounds {x} (h : x ∈ range p.paint) : |x 1-p.y| ≤ 2*w ∧ x ∈ court D w := by
  obtain ⟨⟨⟨a,t⟩,u⟩,rfl⟩ := h
  let q := p.panel.corner (11*D) (110*w) (a,u,t)
  have d := p.wide
  have k := p.large
  obtain ⟨⟨l,r⟩,b,⟨c,e⟩,_⟩ := p.panel.corner_box (d := 11*D) (e := 110*w)
    (by linarith) (by linarith) (a,u,t)
  rw [paint,p.position]
  change |p.y+q 1-p.y| ≤ _ ∧ |signed p.b (q 0)| ≤ _ ∧ |p.y+q 1| ≤ _ ∧ |q 2| ≤ _ ∧ (_ → q 2 ≤ _)
  rw [add_sub_cancel_left,abs_signed]
  exact ⟨b,abs_le.mpr ⟨by linarith,r⟩,(abs_add_le _ _).trans (by linarith [p.site.2]),
    abs_le.mpr ⟨by linarith,by linarith⟩,fun _ => e⟩

def raised : Patch p.n (2*w) where
  map := ⟨fun x => ((p.panel.map x).1,signed p.b (p.panel.map x).2), by
    unfold signed; split <;> fun_prop⟩
  inj := by
    intro x y e
    obtain ⟨u,v⟩ := Prod.mk.inj e
    apply p.panel.inj; apply Prod.ext u
    change signed p.b _ = signed p.b _ at v
    unfold signed at v; split at v; exact v; exact neg_injective v
  bound := by
    intro x; simp only [ContinuousMap.coe_mk,Prod.norm_def,Real.norm_eq_abs,abs_signed]
    exact p.panel.bound x
  gap := by
    intro i j ne
    have h := p.panel.gap i j ne
    simp only [ContinuousMap.coe_mk,Prod.dist_eq,Real.dist_eq,signed]
    split; exact h
    rw [neg_sub_neg,abs_sub_comm (p.panel.map (label j,center)).2]; exact h

def endPort (i : Bool) : Port w :=
  ⟨if i then none else some p.b,(p.y,0),p.n,if i then p.raised else p.panel⟩

def atEnd : Bool → unitInterval
  | false => 0
  | true => 1

theorem terminal (i x u) : p.paint ((x,atEnd i),u) =
    put D w (p.endPort i).g ((p.endPort i).point x u) 0 := by
  have h := (le_abs_self _).trans (p.panel.widths (x,u)).2
  change p.move (knee (11*D) (110*w) (p.panel.map (x,u)) (atEnd i)) = _
  cases i
  · rw [atEnd,knee_start (by linarith [p.wide,p.large]),p.position]
    change _ = put D w (some p.b) ((p.y,0)+p.panel.map (x,u)) 0
    rw [side,add_zero]; simp only [Prod.fst_add,Prod.snd_add,zero_add]; rfl
  rw [atEnd,knee_end (by linarith [p.large]),p.position]
  change _ = put D w none ((p.y,0)+p.raised.map (x,u)) 0
  rw [top,add_zero]; simp only [Prod.fst_add,Prod.snd_add,zero_add]; rfl

theorem near {g q t} (ht : -1 < t) (mem : put D w g q t ∈ (fun x => p.paint (x,center)) '' p.ink) :
    ∃ i, (p.endPort i).g = g ∧ ∃ j, (p.endPort i).point (label j) center = q := by
  obtain ⟨⟨x,s⟩,⟨j,hj⟩,e⟩ := mem
  change label j = x at hj; subst x
  let a := p.panel.corner (11*D) (110*w) (label j,center,s)
  let r := p.panel.map (label j,center)
  change p.move a = _ at e
  rw [p.position] at e
  have d := p.wide
  have k := p.large
  have u : r.2 ≤ 2*w := (le_abs_self _).trans (p.panel.widths _).2
  have v : - (2*w) ≤ a 0 := (p.panel.corner_box (d := 11*D) (e := 110*w)
    (by linarith) (by linarith) (label j,center,s)).1.1
  have h : a 0 = r.2 ∨ a 2 = r.2 := (p.panel.corner_box (d := 11*D) (e := 110*w)
    (by linarith) (by linarith) (label j,center,s)).2.2.2
  cases g with
  | some b =>
    rw [side] at e
    have ex : signed p.b (a 0) = signed b (11*D+t) := congrArg (fun x : Space => x 0) e
    have eq : p.b = b := by
      unfold signed at ex
      split at ex <;> split at ex <;> first | linarith only [ex,v,ht,k,d] | simp_all only [Bool.not_eq_true]
    subst b
    have far : a 0 = 11*D+t := by
      unfold signed at ex; split at ex; exact ex; exact neg_injective ex
    have ez : a 2 = q.2 := congrArg (fun x : Space => x 2) e
    have z := h.resolve_left (by linarith)
    refine ⟨false,rfl,j,Prod.ext (congrArg (fun x : Space => x 1) e) ?_⟩
    exact (zero_add _).trans (z.symm.trans ez)
  | none =>
    rw [top] at e
    have ez : a 2 = 110*w+t := congrArg (fun x : Space => x 2) e
    have ex : signed p.b (a 0) = q.2 := congrArg (fun x : Space => x 0) e
    have x := h.resolve_right (by linarith)
    refine ⟨true,rfl,j,Prod.ext (congrArg (fun x : Space => x 1) e) ?_⟩
    exact (zero_add _).trans ((congrArg (signed p.b) x.symm).trans ex)

def stand : Stand D w Bool p.Strip where
  port := p.endPort
  rim i := range (fun x => (x,atEnd i))
  ink := p.ink
  paint := p.paint
  emb := p.embedded
  inside _ h := (p.bounds h).2
  pipes := p.pipes
  fit i u := by
    rw [← range_comp']; exact congrArg range (funext fun x => p.terminal i x u)
  hits i j := ⟨(label j,atEnd i),⟨j,rfl⟩,p.terminal i (label j) center⟩
  near _ _ _ _ ht _ h := p.near ht h

end Bypass

#print axioms Bypass.embedded
#print axioms Bypass.near
#print axioms Bypass.stand

end Diao
end
