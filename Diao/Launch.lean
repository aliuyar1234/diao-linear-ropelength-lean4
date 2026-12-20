module

public import Diao.Transit

/-!
Attach the itinerary to the last bank. The set of active labels is the
trace at depth zero, not a selection made on the image. This permits a
statement about the whole collar, including any empty components.
-/

@[expose] public section

open Set hiding center
open Topology Function
open scoped InnerProductSpace

noncomputable section
namespace Diao

open Rack Gate

variable {D w G o : ℝ} {b : Box} {g : Gate}

namespace Avenue

variable (r : Avenue D w none)

def narrow := ∀ i, |(r.b i).1| ≤ D/8

def active := {a : r.Ring × Depth | r.lines a.1 ∧ a.2 = center}

def coords (a : r.Ring × Depth) := r.finish a.1 a.2

variable (len : r.span = 50*D-110*w)

include len in
lemma atRoof (x u) : r.endAt x u = !₂[(r.finish x u).2,(r.finish x u).1,50*D] := by
  rw [endAt,r.one,top,len,add_sub_cancel]

lemma cont : Continuous (uncurry r.endAt) :=
  r.embedded.continuous.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

theorem end_inj : Injective (uncurry r.endAt) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ e
  obtain ⟨a,b⟩ := Prod.mk.inj (r.embedded.injective e)
  exact Prod.ext (Prod.mk.inj a).1 b

def ribbon (h : r.narrow) : Ribbon r.active D where
  point := ⟨r.coords,by
    have eq : r.coords = fun p => (uncurry r.endAt p 1,uncurry r.endAt p 0) := by
      funext ⟨x,u⟩
      change r.coords (x,u) = (r.endAt x u 1,r.endAt x u 0)
      rw [r.atRoof len]; rfl
    rw [eq]; have c := r.cont; fun_prop⟩
  inj := by
    rintro ⟨x,u⟩ ⟨y,v⟩ e
    apply r.end_inj
    change r.endAt x u = r.endAt y v
    change r.finish x u = r.finish y v at e
    rw [r.atRoof len,r.atRoof len,e]
  gap := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩ ⟨y,v⟩ ⟨hy,hv⟩ ne
    change u = center at hu; change v = center at hv
    subst u; subst v
    have sp := r.end_spacing _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ (fun e => ne (r.end_inj e))
    dsimp only at sp
    rw [r.atRoof len,r.atRoof len] at sp
    change 1/4 ≤ dist (r.finish x center) (r.finish y center)
    rw [Prod.dist_eq]
    by_contra! bad
    obtain ⟨a,b⟩ := max_lt_iff.mp bad
    have le := (sq_le_sq₀ (by norm_num) dist_nonneg).mpr sp
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three] at le
    change _ ≤ dist (r.finish x center).2 (r.finish y center).2 ^ 2 +
      dist (r.finish x center).1 (r.finish y center).1 ^ 2 + dist (50*D) (50*D) ^ 2 at le
    rw [dist_self] at le
    linarith only [le,(sq_lt_sq₀ dist_nonneg (by norm_num)).mpr a,
      (sq_lt_sq₀ dist_nonneg (by norm_num)).mpr b]
  bound := by
    rintro ⟨x,u⟩
    obtain ⟨a,c⟩ := (r.panels x.1).widths (x.2,u)
    have m : |(r.b x.1).2| ≤ D/8 := (r.fits.output x.1).2
    refine ⟨(abs_add_le _ _).trans ?_,(abs_add_le _ _).trans ?_⟩
    · linarith only [h x.1,a,r.wide,r.large]
    linarith only [m,c,r.wide,r.large]

def swap : Runway r ≃ₜ (r.Ring × Depth) × unitInterval :=
  ((Homeomorph.prodAssoc _ _ _).trans
    ((Homeomorph.refl r.Ring).prodCongr (Homeomorph.prodComm _ _))).trans
    (Homeomorph.prodAssoc _ _ _).symm

theorem swap_ink : r.swap '' inkOn r = r.active ×ˢ univ := by
  ext p; constructor
  · rintro ⟨_,⟨⟨x,t⟩,hx,rfl⟩,rfl⟩; exact ⟨⟨hx,rfl⟩,trivial⟩
  rintro ⟨⟨hx,hu⟩,_⟩
  exact ⟨((p.1.1,p.2),p.1.2),⟨(p.1.1,p.2),hx,Prod.ext rfl hu.symm⟩,rfl⟩

end Avenue

variable {r : Avenue D w none}

structure Landed (b : Box) (o : ℝ) (g : Gate) (u : Outgoing G r) : Prop where
  sub : shift o '' range u.route ⊆ gutter b D o
  face : ∀ x v, shift o (u.route ((x,1),v)) = dock b g (r.finish x v)
  collar : ∀ q, wall b g - 1 < ⟪bearing g,shift o (u.route q)⟫_ℝ →
    shift o (u.route q) ∈ LineThrough (dock b g (r.finish q.1.1 q.2)) (bearing g)

theorem Landed.only {u : Outgoing G r} (h : Landed b o g u) (q)
    (e : ⟪bearing g,shift o (u.route q)⟫_ℝ = wall b g) : q.1.2 = 1 := by
  obtain ⟨t,eq⟩ := h.collar q (by linarith)
  rw [← eq,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,bearing_unit,dock_level] at e
  have zero : t = 0 := by linarith
  dsimp only at eq
  rw [zero,zero_smul,add_zero,← h.face] at eq
  exact congrArg (fun p : Runway r => p.1.2) (u.emb.injective ((shift o).injective eq.symm))

theorem Bay.launch (bay : Bay b D G o) (len : r.span = 50*D-110*w) (n : r.narrow) (g : Gate) :
    ∃ u : Outgoing G r, Landed b o g u := by
  let _ : ∀ i, T2Space (Label (r.n i)) := fun i => by
    let _ : Fact (0 < Belt.period (r.n i)) := ⟨Belt.pos _⟩
    unfold Label; infer_instance
  let _ : T2Space r.Ring := by unfold Avenue.Ring; infer_instance
  obtain ⟨f,h⟩ := bay.transit (r.ribbon len n) g
  let F := f.draw ∘ r.swap
  have emb : IsClosedEmbedding F := f.emb.comp r.swap.isClosedEmbedding
  have first (x v) : F ((x,0),v) = r.endAt x v := (h.start (x,v)).trans (r.atRoof len x v).symm
  have near (q : Runway r) (lo : |F q 0| < G+1) : 50*D ≤ F q 2 ∧ (F q 2 < 50*D+1 →
      F q 0 = (r.finish q.1.1 q.2).2 ∧ F q 1 = (r.finish q.1.1 q.2).1) :=
    h.leaves (q.1.1,q.2) q.1.2 lo
  have only (q) (lo : |F q 0| ≤ G) (hi : F q 2 ≤ 50*D) : q.1.2 = 0 := by
    obtain ⟨ge,t⟩ := near q (by linarith)
    obtain ⟨x,y⟩ := t (by linarith)
    have eq : F q = F ((q.1.1,0),q.2) := by
      rw [first,r.atRoof len]; ext i; fin_cases i; exacts [x,y,hi.antisymm ge]
    exact congrArg (fun p : Runway r => p.1.2) (emb.injective eq)
  have up : Rise G r (range F) (F '' inkOn r) := by
    refine ⟨image_subset_range _ _,?_,?_,?_⟩
    · unfold F; rw [image_comp,r.swap_ink]; exact f.pipe
    · rintro _ ⟨q,rfl⟩; exact or_iff_not_imp_right.mpr fun bad => (near q (lt_of_not_ge bad)).1
    rintro _ ⟨_,⟨⟨x,t⟩,hx,rfl⟩,rfl⟩ lo hi
    obtain ⟨a,c⟩ := (near ((x,t),center) lo).2 hi
    refine ⟨r.endAt x center,⟨x,hx,rfl⟩,?_⟩
    rw [r.atRoof len]; exact parallel_z a c
  refine ⟨⟨F,emb,first,only,up⟩,?_,?_,?_⟩
  · rintro _ ⟨_,⟨q,rfl⟩,rfl⟩; exact h.whereAt (q.1.1,q.2) q.1.2
  · exact fun x v => h.finish (x,v)
  exact fun q => h.lands (q.1.1,q.2) q.1.2

#print axioms Avenue.ribbon
#print axioms Landed.only
#print axioms Bay.launch

end Diao
end
