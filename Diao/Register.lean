module

public import Diao.Break

/-!
The three face graphs use only the labels on the original surface and
the prescribed two-dimensional endpoints. Neither the mechanism for
cutting the collar nor any data in the interior of a route occur there.
-/

@[expose] public section

open Function Set Topology
open scoped InnerProductSpace

noncomputable section
namespace Diao

theorem Boundary.same {P Q : Boundary} (n : P.normal = Q.normal) (l : P.level = Q.level)
    (h : ∀ x y, P.pair x y ↔ Q.pair x y) : P = Q := by
  have e : P.pair = Q.pair := funext fun x => funext fun y => propext (h x y)
  cases P; cases Q; congr

namespace Concourse

variable {C L R U : Set Space} {I J P : Boundary} {a : Roll} {b b' : Box} {g : Gate}
  {D w G o : ℝ} {X : Type} [TopologicalSpace X] {s : Gate → Set X} {K : Set X}
  {r : ∀ g, Avenue D w g} (c : Concourse s K r) (F : CoreSource C s K)

def seam (g : Gate) := {p | ∃ x u, F.labelAt p (c.edge g x u)}

def flank (i : Bool) (G o : ℝ) : Boundary where
  normal := -bearing (some i)
  level := -faceLimit D G o (some i)
  pair p y := ∃ x u, F.labelAt p (c.edge (some i) x u) ∧
    let q := (r (some i)).finish x u
    y = !₂[o+signed i G,q.1,q.2]

def exit (b : Box) (g : Gate) : Boundary where
  normal := bearing g
  level := wall b g
  pair p y := ∃ x u, F.labelAt p (c.edge none x u) ∧ y = dock b g ((r none).finish x u)

theorem section_flank (i : Bool) (G o) : (c.flank F i G o).section = c.seam F (some i) := by
  ext p
  constructor
  · rintro ⟨y,x,u,h,_⟩; exact ⟨x,u,h⟩
  rintro ⟨x,u,h⟩; exact ⟨_,x,u,h,rfl⟩

theorem section_exit (b g) : (c.exit F b g).section = c.seam F none := by
  ext p
  constructor
  · rintro ⟨y,x,u,h,_⟩; exact ⟨x,u,h⟩
  rintro ⟨x,u,h⟩; exact ⟨_,x,u,h,rfl⟩

theorem side_at (i : Bool) (v : Avenue D w (some i)) (len : v.span = bankLength D w G (some i))
    (x u) (o : ℝ) : shift o (v.endAt x u) = !₂[o+signed i G,(v.finish x u).1,(v.finish x u).2] := by
  rw [Avenue.endAt,v.one,Gate.side,len,bankLength,add_sub_cancel,shift_at]; rfl

variable [CompactSpace X]

theorem side_boundary (len : ∀ g, (r g).span = bankLength D w G g) (high : 1000*D ≤ G)
    (i o) : c.entry (c.core F) (some i) G o = c.flank F i G o := by
  refine Boundary.same rfl rfl ?_
  intro p y
  constructor
  · rintro ⟨hp,eq,rfl⟩
    let a := (c.core F).read ⟨p,hp⟩
    have mem : c.mount.sew a ∈ range (uncurry (r (some i)).endAt) :=
      (c.end_set len high _).subset ⟨mem_range_self _,eq⟩
    obtain ⟨⟨x,u⟩,e⟩ := mem
    have label : a = c.edge (some i) x u := c.embedded.injective (e.symm.trans (c.edge_end _ _ _).symm)
    refine ⟨x,u,(c.side_label F _ _ _ _).mp ⟨hp,label⟩,?_⟩
    exact (congrArg (shift o) e.symm).trans (side_at _ _ (len _) x u o)
  rintro ⟨x,u,pair,rfl⟩
  obtain ⟨hp,eq⟩ := (c.side_label F _ _ _ _).mpr pair
  refine ⟨hp,?_⟩
  dsimp only
  rw [eq,c.edge_end]
  exact ⟨(r _).end_depth (len _) _ _,(side_at _ _ (len _) _ _ _).symm⟩

theorem top_boundary (b g) : outlet b g (c.outer F) = c.exit F b g := by
  refine Boundary.same rfl rfl ?_
  intro p y
  constructor
  · rintro ⟨hp,h,rfl⟩
    let z := (c.outer F).read ⟨p,hp⟩
    exact ⟨z.1.1,z.2,(c.top_label F _ _ _).mp ⟨hp,Prod.ext (Prod.ext rfl h) rfl⟩,rfl⟩
  rintro ⟨x,u,pair,rfl⟩
  obtain ⟨hp,eq⟩ := (c.top_label F _ _ _).mpr pair
  refine ⟨hp,?_⟩
  dsimp only; rw [eq]; exact ⟨rfl,rfl⟩

theorem cast (len : ∀ t, (r t).span = bankLength D w G t) (high : 1000*D ≤ G)
    (n : (r none).narrow) (cover : L ∪ R ∪ F.src = U)
    (l : L ∩ F.src ⊆ c.seam F (some false)) (k : R ∩ F.src ⊆ c.seam F (some true))
    (li : I.move a.move.symm = c.flank F false G o) (rj : J.move a.move.symm = c.flank F true G o)
    (out : ((c.exit F (a.box b') g).move a.move).move (b.restore b') = P) :
    Casting C U L R P I J b b' D G o := by
  refine ⟨a,g,w,X,_,inferInstance,s,K,r,c,c.core F,c.outer F,len,n,c.split F,?_⟩
  rw [c.all,c.side_boundary F len high,c.side_boundary F len high,c.top_boundary,
    c.section_flank,c.section_flank]
  exact ⟨cover,l,k,li,rj,out⟩

end Concourse

#print axioms Concourse.side_boundary
#print axioms Concourse.top_boundary
#print axioms Concourse.cast

end Diao
end
