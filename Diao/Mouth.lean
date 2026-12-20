module

public import Diao.Boundary

/-!
Compute the input and output boundary graphs from the abstract sources.
Neither of these prescriptions depends on a realization of either child,
or on a choice of route from the middle of the gap to the exterior.
-/

@[expose] public section

open Set hiding center
open scoped InnerProductSpace

noncomputable section
namespace Diao

open Rack

variable {D w G o δ : ℝ} {C : Set Space} {b : Box} {g : Gate} {Y Z : Tile}

theorem Tile.Fits.move (h : Y.Fits Z) (M : Motion) : (Y.move M).Fits (Z.move M) := by
  refine ⟨fun x hx => congrArg M (h.agree hx),?_⟩
  rw [Tile.move_target,Tile.move_target,← image_inter M.injective]
  exact (image_mono h.meet).trans_eq (image_image ..)

theorem Tile.weld_move (h : Y.Fits Z) (M : Motion) :
    (Tile.weld h).move M = Tile.weld (h.move M) := by
  unfold weld move
  congr 1
  funext x
  by_cases hx : x ∈ Y.src <;> simp [paste,hx]

variable {a : Avenue D w none}

def outlet (b : Box) (g : Gate) (q : Source C (inkOn a)) : Boundary where
  normal := bearing g
  level := wall b g
  pair x y := ∃ hx : x ∈ q.src, let z := q.read ⟨x,hx⟩
    z.1.2 = 1 ∧ y = dock b g (a.finish z.1.1 z.2)

theorem Landed.shows {u : Outgoing G a} (h : Landed b o g u) (small : δ ≤ 1/2)
    (q : Source C (inkOn a)) : ((q.tile u.emb).move (shift o)).Shows C δ (outlet b g q) := by
  have eq (x) (hx : x ∈ q.src) : ((q.tile u.emb).move (shift o)).f x =
      shift o (u.route (q.read ⟨x,hx⟩)) := congrArg (shift o) (q.value _ x hx)
  have last (z : Runway a) (e : z.1.2 = 1) :
      shift o (u.route z) = dock b g (a.finish z.1.1 z.2) := by
    rcases z with ⟨⟨x,t⟩,v⟩
    change t = 1 at e; subst t; exact h.face _ _
  constructor
  · intro x y
    constructor
    · rintro ⟨hx,t,rfl⟩; exact ⟨hx,(eq x hx).trans (last _ t),dock_level ..⟩
    rintro ⟨hx,rfl,e⟩
    rw [eq x hx] at e ⊢
    exact ⟨hx,h.only _ e,last _ (h.only _ e)⟩
  rintro _ ⟨x,⟨hx,hc⟩,rfl⟩ near
  rw [eq x hx] at near ⊢
  let z := q.read ⟨x,hx⟩
  change wall b g - 2*δ < ⟪bearing g,shift o (u.route z)⟫_ℝ at near
  have mark : z ∈ inkOn a := q.ink.subset (mem_image_of_mem _ (show (⟨x,hx⟩:q.src).val ∈ C from hc))
  obtain ⟨⟨p,t⟩,hp,hz⟩ := mark
  have endMark : ((p,1),center) ∈ inkOn a := ⟨(p,1),hp,rfl⟩
  obtain ⟨y,hy,e⟩ := q.ink.symm.subset endMark
  have line := h.collar z (by linarith)
  change ((p,t),center) = z at hz
  rw [← hz] at line
  refine ⟨y,hy,dock b g (a.finish p center),⟨y.property,?_⟩,?_⟩
  · change (q.read y).1.2 = 1 ∧ _
    rw [e]; exact ⟨rfl,rfl⟩
  change shift o (u.route z) ∈ _
  rw [← hz]; exact line

namespace Concourse

variable {X : Type} [TopologicalSpace X] {s : Gate → Set X} {K : Set X}
  {r : ∀ g, Avenue D w g} (c : Concourse s K r)
  (f : CoreSource C s K) (q : Source C (inkOn (r none)))

def entry (g : Gate) (G o : ℝ) : Boundary where
  normal := -bearing g
  level := -faceLimit D G o g
  pair x y := ∃ hx : x ∈ f.src, let z := c.mount.sew (f.read ⟨x,hx⟩)
    ⟪bearing g,z⟫_ℝ = limitAt D G g ∧ y = shift o z

variable (len : ∀ g, (r g).span = bankLength D w G g) (high : 1000*D ≤ G)
  (u : Outgoing G (r none)) (h : c.Aligned f q)

include len high in
theorem entry_mark {x y : Space} (hx : x ∈ C) (pair : (c.entry f g G o).pair x y) :
    y ∈ shift o '' (r g).endMarks := by
  obtain ⟨inF,e,rfl⟩ := pair
  let z := c.mount.sew (f.read ⟨x,inF⟩)
  have marked : f.read ⟨x,inF⟩ ∈ midset (Flanges.extend s K) :=
    f.ink.subset (mem_image_of_mem _ (show (⟨x,inF⟩:f.src).val ∈ C from hx))
  have hit : z ∈ c.wire := by
    obtain ⟨v,hv,eq⟩ := marked
    exact ⟨v,hv,congrArg c.mount.sew eq⟩
  change ⟪bearing g,z⟫_ℝ = limitAt D G g at e
  obtain ⟨p,hp,ep,t,eq⟩ := c.last_unit len high (g := g) hit (by linarith)
  rw [← eq,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,bearing_unit,ep] at e
  have zero : t = 0 := by linarith
  dsimp only at eq; rw [zero,zero_smul,add_zero] at eq
  exact ⟨p,hp,congrArg (shift o) eq⟩

variable [CompactSpace X]

theorem flush (beyond : ∀ y ∈ Y.target, faceLimit D G o g ≤ ⟪bearing g,y⟫_ℝ)
    (overlap : Y.src ∩ (f.src ∪ q.src) ⊆ (c.entry f g G o).section)
    (face : Y.Shows C δ (c.entry f g G o)) :
    Flush Y (c.bridge len high u f q h o) C (bearing g) (faceLimit D G o g) δ
      (shift o '' (r g).endMarks) := by
  refine ⟨beyond,?_,?_,?_⟩
  · intro x hx e
    have m := (face.values x (Y.f x)).mpr ⟨hx,rfl,by
      change ⟪-bearing g,Y.f x⟫_ℝ = -faceLimit D G o g; rw [inner_neg_left,e]⟩
    obtain ⟨inF,_⟩ := m
    exact .inl inF
  · intro x hx
    obtain ⟨y,pair⟩ := overlap hx
    have eq := ((face.values _ _).mp pair).2.1
    obtain ⟨inF,_,rfl⟩ := pair
    refine eq.trans (congrArg (shift o) ?_)
    exact ((Tile.paste_left (f.tile c.embedded) (q.tile u.emb) inF).trans (f.value _ _ inF)).symm
  intro y hy near
  obtain ⟨x,hx,z,pair,t,eq⟩ := face.collar y hy (by
    change -faceLimit D G o g - 2*δ < ⟪-bearing g,y⟫_ℝ; rw [inner_neg_left]; linarith)
  refine ⟨z,c.entry_mark f len high hx pair,-t,?_⟩
  change z + t • -bearing g = y at eq
  simpa using eq

end Concourse

#print axioms Landed.shows
#print axioms Concourse.entry_mark
#print axioms Concourse.flush

end Diao
end
