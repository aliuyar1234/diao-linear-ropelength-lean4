module

public import Diao.Tracing

/-!
Remaining planar construction. Traces of simple walls in a transverse
triangulation suffice; balance is not a hypothesis. A distinguished
triangular face plays the role of a small crossing disk, a strip between
windows, or the innermost chord region, when one of these is needed.
-/

@[expose] public section

open Function Set

noncomputable section
namespace Diao

namespace Material

variable {D : Diagram} {g : D.Guard}

def Paved (G : Set (Material g)) (p : Material g) : Prop :=
  ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (M : Mesh V F) (A : Scaffold p.size M)
    (load : Sym2 V → ℕ) (f : F),
    M.Closed ∧ Nonempty (M.Stars Surgery.Sphere) ∧ Fintype.card V ≤ 64*p.size.order ∧
    (∀ e, load e ≤ 4) ∧ p.Feature A load f ∧
    ∀ t, ∀ c : M.Contour t, ∃ l k : G, Tracing p l.val k.val A t (c.cost load) ∧
      (0 < p.size.crossings → t = Mesh.lone f → l.val.Badge)

variable {G : Set (Material g)} (root : start g ∈ G) (lift : g.Lift)
  (paved : ∀ p ∈ G, Paved G p)

include paved

theorem scaffolds : HasScaffolds (canvas root lift).size (canvas root lift).cut := by
  intro p
  obtain ⟨V,F,fv,ff,M,A,load,_,cl,stars,small,unit,_,draw⟩ := paved p.val p.property
  refine ⟨V,F,fv,ff,M,A,cl,stars,small,?_⟩
  intro t _ c
  obtain ⟨l,k,route,_⟩ := draw t c
  exact ⟨_,c.bound unit,l,k,Opened.cut root lift route.opened,route.counts cl⟩

theorem shave (hn : 0 < D.n) : (canvas root lift).Shave := by
  intro p
  obtain ⟨V,F,fv,ff,M,A,load,f,cl,_,_,_,feat,draw⟩ := paved p.val p.property
  obtain ⟨c,cost⟩ := cl.face_cut f load
  obtain ⟨l,k,route,square⟩ := draw _ c
  rw [cost] at route
  have actual : (canvas root lift).cut p l k := Opened.cut root lift route.opened
  obtain ⟨v,n⟩ := route.opened.sums
  obtain ⟨lft,rgt⟩ := route.counts cl
  obtain ⟨one,rem,inside⟩ := lone_counts (A := A) cl f (M.faceCost load f)
  rw [← lft] at one inside
  rw [← rgt] at rem
  rcases Nat.eq_zero_or_pos p.val.size.crossings with none|has
  · have pos := p.val.windows_pos hn none
    have zeros := Nat.add_eq_zero_iff.mp (v.trans none)
    rcases eq_or_lt_of_le (show 1 ≤ p.val.h from pos) with single|many
    · rcases le_or_gt p.val.size.ends 2 with few|several
      · exact .inl ⟨single.symm,p.val.primitive hn lift single.symm none few⟩
      obtain ⟨off,touch,pair⟩ := feat.2.2 none single.symm several
      rw [off,mul_zero,add_zero] at n
      rw [pair,off,add_zero] at inside
      refine .inr (.inr ⟨l,k,actual,zeros.1,zeros.2,n,.inr ⟨one,?_,single.symm,?_,?_⟩⟩)
      · change k.val.size.windows = 1; omega
      · change 0 < l.val.size.ends; omega
      change 0 < k.val.size.ends; omega
    obtain ⟨off,touch⟩ := feat.2.1 none many
    rw [off,mul_zero,add_zero] at n
    refine .inr (.inr ⟨l,k,actual,zeros.1,zeros.2,n,.inl ⟨one,?_,?_⟩⟩)
    · change 0 < k.val.size.windows; omega
    change k.val.size.windows + 1 = p.val.h; omega
  have badge := square has rfl
  rw [badge.one] at v
  rw [badge.four,feat.1 has] at n
  refine .inr (.inl ⟨l,k,actual,⟨one,?_⟩,badge.four,(add_comm _ _).trans v,?_⟩)
  · obtain ⟨z,s,hs,eq⟩ := badge
    exact l.val.isolated lift one z hs eq
  change k.val.size.ends = p.val.size.ends + 4; omega

#print axioms scaffolds
#print axioms shave

end Material

def Paving : Prop := ∀ D : Diagram, 0 < D.n → ∀ g : D.Guard,
  ∃ G : Set (Material g), Material.start g ∈ G ∧ ∀ p ∈ G, Material.Paved G p

theorem Paving.cuts (h : Paving) : PaperCuts := by
  intro D hn
  obtain ⟨g⟩ := D.guard
  obtain ⟨lift⟩ := g.lift
  obtain ⟨G,root,all⟩ := h D hn g
  exact ⟨Material.canvas root lift,Material.scaffolds root lift all,Material.shave root lift all hn⟩

#print axioms Paving.cuts

end Diao
end
