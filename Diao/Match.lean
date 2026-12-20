module

public import Diao.Parade

/-!
Match the three prescribed rows including the *entire* bilateral collars.
The input about the source consists of an identification with a surface
with flanges, the two overlaps and a labeling of each socket. In
particular it is independent of the trajectories used in the transfers.
-/

@[expose] public section

open Set Function Topology
open scoped InnerProductSpace

noncomputable section
namespace Diao

theorem Boundary.compare {P Q : Boundary} (h : ∀ x : Space,
    ⟪P.normal,x⟫_ℝ - P.level = ⟪Q.normal,x⟫_ℝ - Q.level)
    (e : ∀ x y, P.pair x y ↔ Q.pair x y) : P = Q := by
  have l : P.level = Q.level := by simpa using h 0
  exact same (ext_inner_right ℝ (fun x => by simpa only [l,sub_left_inj] using h x)) l e

variable {D w G o t : ℝ} {g : Gate} {b c : Box} {a d : Roll} {i : Bool}
  {C U L R : Set Space} {I X : Type} [TopologicalSpace X] {s : Gate → Set X}
  {K : Set X} {r : ∀ g, Avenue D w g} {Q : Gate → Lineup}

namespace Concourse

variable (W : Concourse s K r) (F : CoreSource C s K)

def Reads (Q : Gate → Lineup) (a d : Roll) := ∀ g p z, (Q g).shows p z ↔
  ∃ x u, F.labelAt p (W.edge g x u) ∧ z = viewed a d g ((r g).finish x u)

variable {W F}

theorem Reads.child (h : W.Reads F Q a d)
    (pos : t + signed (!i) (b.x/2) = o + signed i G) :
    (((Q (some i)).front b (!i)).move (shift t)).move a.move.symm = W.flank F i G o := by
  refine Boundary.compare ?_ ?_
  · intro x
    obtain ⟨y,rfl⟩ := a.move.symm.surjective x
    obtain ⟨x,rfl⟩ := (shift t).surjective y
    rw [Boundary.offset,Boundary.offset]
    change ⟪bearing (some (!i)),x⟫_ℝ - b.x/2 =
      ⟪-bearing (some i),a.move.symm (shift t x)⟫_ℝ - -faceLimit D G o (some i)
    rw [inner_neg_left,bearing_side,bearing_side,a.back]
    change signed (!i) (x 0) - b.x/2 = -signed i (t + x 0) - _
    cases i <;> simp [signed,left_limit,right_limit] at pos ⊢ <;> linarith
  have move (q : Point) : shift t (dock b (some (!i)) (a.intoChild i q)) =
      a.move !₂[o+signed i G,q.1,q.2] := by
    rw [a.in_space _ q,shift_at]
    cases i <;> simp [dock,Roll.intoChild,mirrorY,signed] at pos ⊢ <;> rw [pos]
  intro p y
  change (∃ z, (Q (some i)).shows p z ∧ (shift t).symm (a.move y) = dock b (some (!i)) z) ↔ _
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨x,u,hx,rfl⟩ := (h _ _ _).mp hz
    exact ⟨x,u,hx,a.move.injective (((shift t).symm_apply_eq.mp e).trans (move _))⟩
  rintro ⟨x,u,hx,rfl⟩
  exact ⟨_,(h _ _ _).mpr ⟨x,u,hx,rfl⟩,(shift t).symm_apply_eq.mpr (move _).symm⟩

theorem Reads.parent (h : W.Reads F Q a d) (land : a.Lands b c i g d) :
    ((W.exit F (a.box c) g).move a.move).move (b.restore c) = (Q none).front b i := by
  refine Boundary.compare ?_ ?_
  · intro x
    obtain ⟨y,rfl⟩ := (b.restore c).surjective x
    obtain ⟨x,rfl⟩ := a.move.surjective y
    rw [Boundary.offset,Boundary.offset]
    exact congrArg₂ (· - ·) (land.faces.2 x).symm land.faces.1
  intro p y
  change (∃ x u, F.labelAt p (W.edge none x u) ∧ a.move.symm ((b.restore c).symm y) =
    dock (a.box c) g ((r none).finish x u)) ↔ _
  constructor
  · rintro ⟨x,u,hx,e⟩
    refine ⟨_,(h _ _ _).mpr ⟨x,u,hx,rfl⟩,?_⟩
    exact ((b.restore c).symm_apply_eq.mp (a.move.symm_apply_eq.mp e)).trans (land.points _)
  rintro ⟨z,hz,rfl⟩
  obtain ⟨x,u,hx,rfl⟩ := (h _ _ _).mp hz
  exact ⟨x,u,hx,a.move.symm_apply_eq.mpr ((b.restore c).symm_apply_eq.mpr (land.points _).symm)⟩

theorem Reads.on_section (h : W.Reads F Q a d) (j : Bool) (b : Box) :
    ((Q (some j)).front b (!j)).section = W.seam F (some j) := by
  ext p
  constructor
  · rintro ⟨y,z,hz,_⟩
    obtain ⟨x,u,hx,_⟩ := (h _ _ _).mp hz
    exact ⟨x,u,hx⟩
  rintro ⟨x,u,hx⟩
  exact ⟨_,_,(h _ _ _).mpr ⟨x,u,hx,rfl⟩,rfl⟩

end Concourse

def Lineup.sources (q : Lineup) := {p | ∃ j < q.count, ∃ v, q.print j p v}

theorem Lineup.section (q : Lineup) (b i) : (q.front b i).section = q.sources := by
  ext p
  constructor
  · rintro ⟨_,_,⟨j,hj,v,hv,_⟩,_⟩; exact ⟨j,hj,v,hv⟩
  rintro ⟨j,hj,v,hv⟩; exact ⟨_,_,⟨j,hj,v,hv,rfl⟩,rfl⟩

open Gate Rack Flanges

namespace Stand

variable (S : Stand D w I X)

def pin (j : I) (x : Label (S.port j).n) (u : Depth) : S.socket (S.port j).g := by
  have h := (S.fit j u).symm.subset (mem_range_self x)
  exact ⟨h.choose,mem_iUnion.mpr ⟨⟨j,rfl⟩,h.choose_spec.1⟩⟩

theorem hit_pin (j : I) (x : Label (S.port j).n) (u : Depth) :
    S.paint (S.pin j x u,u) = put D w (S.port j).g ((S.port j).point x u) 0 :=
  ((S.fit j u).symm.subset (mem_range_self x)).choose_spec.2

def last (j : I) (x : Label (S.port j).n) (u : Depth) :=
  (collar S.socket (S.port j).g (S.pin j x u) 1,u)

abbrev SourceAt (C : Set Space) := Concourse.CoreSource C S.socket S.ink

def Prints (F : S.SourceAt C) (Q : Gate → Lineup) (rank : I → ℕ) (a d : Roll) :=
  ∀ j p v, (Q (S.port j).g).print (rank j) p v ↔ ∃ x u, F.labelAt p (S.last j x u) ∧
    v = viewed a d (S.port j).g ((S.port j).panel.map (x,u))

variable {S} [Finite I] {F : S.SourceAt C} {rank : I → ℕ}

namespace Schedule

variable (A : Schedule S)

theorem last_eq (j : I) (x : Label (S.port j).n) (u : Depth) :
    A.join.edge (S.port j).g ⟨⟨j,rfl⟩,x⟩ u = S.last j x u := by
  unfold Concourse.edge last
  congr 3
  apply Subtype.ext
  have eq := A.join.meet (S.port j).g
    (A.join.locate (S.port j).g ⟨⟨j,rfl⟩,x⟩ u) u
  rw [A.join.located,Avenue.zero] at eq
  exact (Prod.mk.inj (S.emb.injective (eq.symm.trans (S.hit_pin j x u).symm))).1

theorem reads (order : Ranking (fun j => (S.port j).g) (fun g => (Q g).count) rank)
    (sites : ∀ j, viewed a d (S.port j).g (A.target j) = ((Q (S.port j).g).spot (rank j),0))
    (print : S.Prints F Q rank a d) : A.join.Reads F Q a d := by
  have at_port (j : I) (x : Label (S.port j).n) (u) :
      viewed a d (S.port j).g ((A.bank (S.port j).g).finish ⟨⟨j,rfl⟩,x⟩ u) =
        ((Q (S.port j).g).spot (rank j),0) + viewed a d (S.port j).g ((S.port j).panel.map (x,u)) :=
    (viewed_add _ _ _ (A.target j) _).trans (congrArg (· + _) (sites j))
  intro g p z
  constructor
  · rintro ⟨k,lt,v,hv,rfl⟩
    obtain ⟨j,rfl,rfl⟩ := order.full g k lt
    obtain ⟨x,u,hx,rfl⟩ := (print _ _ _).mp hv
    exact ⟨⟨⟨j,rfl⟩,x⟩,u,by rwa [A.last_eq],(at_port j x u).symm⟩
  rintro ⟨⟨⟨j,e⟩,x⟩,u,hx,rfl⟩
  change (S.port j).g = g at e
  subst g
  exact ⟨_,order.bound j,_,(print _ _ _).mpr
    ⟨x,u,Eq.mp (congrArg (F.labelAt p) (A.last_eq j x u)) hx,rfl⟩,at_port j x u⟩

end Schedule

theorem Prints.cast [CompactSpace X] {B₁ B₂ : Box} {t₁ t₂ : ℝ}
    (print : S.Prints F Q rank a d) (st : Stocked S)
    (land : a.Lands b c i g d) (high : 1000*D ≤ G)
    (neg : t₁+B₁.x/2 = o-G) (pos : t₂-B₂.x/2 = o+G)
    (room : ∀ t, (Q t).Room D w)
    (order : Ranking (fun j => (S.port j).g) (fun g => (Q g).count) rank)
    (all : L ∪ R ∪ F.src = U) (l : L ∩ F.src ⊆ (Q (some false)).sources)
    (k : R ∩ F.src ⊆ (Q (some true)).sources) :
    Casting C U L R ((Q none).front b i)
      (((Q (some false)).front B₁ true).move (shift t₁))
      (((Q (some true)).front B₂ false).move (shift t₂)) b c D G o := by
  obtain ⟨A,len,n,sites⟩ := st.rows high a d room order
  have h := A.reads order sites print
  refine A.join.cast F len high n all ?_ ?_ ?_ ?_ (h.parent land)
  · rwa [← h.on_section _ b,Lineup.section]
  · rwa [← h.on_section _ b,Lineup.section]
  · exact h.child (i := false) (by simpa [signed,sub_eq_add_neg] using neg)
  exact h.child (i := true) (by simpa [signed,sub_eq_add_neg] using pos)

end Stand

#print axioms Concourse.Reads.child
#print axioms Concourse.Reads.parent
#print axioms Stand.Schedule.reads
#print axioms Stand.Prints.cast

end Diao
end
