module

public import Diao.Wedge
public import Diao.Shore

/-! Prescribed embedded graphs in Jordan disks. Parametrizations on
adjacent edges only have to agree where the edges meet. -/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao.Paint
open Diagram (Grid)
open Surgery (Sphere)

theorem factor {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] [Nonempty Z] {f : X → Y} {g : X → Z} {B : Set Y}
    (cf : Continuous f) (cg : Continuous g) (full : range f = B)
    (same : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ F : Y → Z, ContinuousOn F B ∧ InjOn F B ∧ F '' B = range g ∧ ∀ x, F (f x) = g x := by
  let h : C(X,B) := ⟨fun x => ⟨f x,full.subset (mem_range_self _)⟩,cf.subtype_mk _⟩
  have sur : Surjective h := by
    intro y; obtain ⟨x,e⟩ := full.symm.subset y.property
    exact ⟨x,Subtype.ext e⟩
  have q := h.continuous.isClosedMap.isQuotientMap h.continuous sur
  have a : FactorsThrough g h := fun x y eq => (same x y).mp (congrArg Subtype.val eq)
  let u := q.lift ⟨g,cg⟩ a
  let F := Function.extend Subtype.val u (fun _ : Y => Classical.arbitrary Z)
  have eq (y : B) : F y = u y := Subtype.val_injective.extend_apply _ _ y
  have ev (x) : F (f x) = g x := (eq (h x)).trans (DFunLike.congr_fun (q.lift_comp ⟨g,cg⟩ a) x)
  refine ⟨F,continuousOn_iff_continuous_domRestrict.mpr (u.continuous.congr fun y => (eq y).symm),?_,?_,ev⟩
  · rw [← full]; rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e; rwa [ev,ev,← same] at e
  rw [← full,← range_comp,show F ∘ f = g from funext ev]

theorem replace {X : Type*} [TopologicalSpace X] {M : Set X} {f g : X → Sphere}
    (cm : IsCompact M) (cf : ContinuousOn f M) (i : InjOn f M)
    (cg : ContinuousOn g M) (j : InjOn g M) (full : g '' M = f '' M)
    (fix : ∀ x ∈ M, f x ∈ frontier (f '' M) → g x = f x) :
    ∃ H : Sphere ≃ₜ Sphere, EqOn H id (interior (f '' M))ᶜ ∧ ∀ x ∈ M, H (f x) = g x := by
  classical
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp cm
  let _ : Nonempty Sphere := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have fibers (x y : M) : f x = f y ↔ g x = g y :=
    (i.eq_iff x.property y.property).trans (j.eq_iff x.property y.property).symm
  obtain ⟨u,cu,iu,hit,ev⟩ := factor cf.domRestrict cg.domRestrict (range_domRestrict f M) fibers
  rw [range_domRestrict,full] at hit
  let U := f '' M
  have cl : IsClosed U := (cm.image_of_continuousOn cf).isClosed
  have stays : EqOn u id (frontier U) := by
    intro y m
    obtain ⟨x,hx,rfl⟩ := cl.frontier_subset m
    exact (ev ⟨x,hx⟩).trans (fix x hx m)
  let F := U.piecewise u id
  have inside : EqOn F u U := piecewise_eqOn _ _ _
  have out : EqOn F id Uᶜ := piecewise_eqOn_compl _ _ _
  have c : Continuous F := continuous_piecewise (fun _ h => stays h) (by rw [cl.closure_eq]; exact cu)
    continuousOn_id
  have bij : Bijective F := by
    have a := iu.bijOn_image.congr inside.symm
    rw [hit] at a
    change BijOn F U U at a
    have b := (bijOn_id Uᶜ).congr out.symm
    have l := a.union b ((injOn_union disjoint_compl_right).mpr
      ⟨a.injOn,b.injOn,fun _ h _ k e => b.mapsTo k (e ▸ a.mapsTo h)⟩)
    rwa [union_compl_self,bijOn_univ] at l
  refine ⟨c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F bij),?_,fun x hx =>
    (inside (mem_image_of_mem _ hx)).trans (ev ⟨x,hx⟩)⟩
  intro x hx
  by_cases m : x ∈ U
  · exact (inside m).trans (stays ⟨subset_closure m,hx⟩)
  exact out m

theorem exterior {U : Set Sphere} (cl : IsClosed U) (con : IsConnected (interior U))
    (j : TauCeti.IsJordanCurve (frontier U)) : IsConnected Uᶜ := by
  obtain ⟨x,hx⟩ := con.1
  obtain ⟨V,W,h,m⟩ := Plot.shores j (fun a => a.2 hx)
  have w : W = interior U := subset_antisymm
    (Plot.capture isOpen_interior h.right.con.2
      (h.right.off.trans (compl_subset_compl.mpr frontier_interior_subset)) ⟨x,m,hx⟩)
    (h.right.absorb con.2 (fun _ y z => z.2 y) ⟨x,hx,m⟩)
  have v : Uᶜ = V := by
    refine subset_antisymm ?_ (fun z n u => h.left.off n ⟨subset_closure u,?_⟩)
    · intro z n
      exact (h.full fun b => n (cl.frontier_subset b)).resolve_right fun a => n (interior_subset (w.subset a))
    exact fun p => disjoint_left.mp h.apart n (w.symm.subset p)
  rw [v]; exact h.left.con

theorem Web.redraw {ι : Type} [Finite ι] {M W : Set Grid} {C : ι → Set Grid}
    (w : Web M W C) (cv : Convex ℝ M) {f g : Grid → Sphere}
    (cf : ContinuousOn f M) (i : InjOn f M) (cg : ContinuousOn g W) (j : InjOn g W)
    (sub : MapsTo g W (f '' M)) (edge : EqOn g f (frontier M)) :
    ∃ H : Sphere ≃ₜ Sphere, EqOn H id (interior (f '' M))ᶜ ∧ EqOn (H ∘ f) g (W ∩ M) := by
  have b := w.compact.isClosed.frontier_subset
  obtain ⟨core,rim⟩ := inside w.compact cf i
  have con : IsConnected (interior (f '' M)) := core ▸
    (cv.interior.isConnected w.filled).image _ (cf.mono interior_subset)
  have jp := (cell w.compact cv w.filled).image (cf.mono b) (i.mono b)
  rw [rim] at jp
  obtain ⟨k,c,l,v,d⟩ := w.paint (exterior (w.compact.image_of_continuousOn cf).isClosed con jp)
    con.2 cg j sub (edge.image_eq.trans rim)
  obtain ⟨H,r,s⟩ := replace w.compact cf i c l d (by
    intro x hx m
    have bd := (i.mem_image_iff b hx).mp (rim.symm.subset m)
    exact (v ⟨w.rim bd,hx⟩).trans (edge bd))
  exact ⟨H,r,fun _ h => (s _ h.2).trans (v h)⟩

#print axioms factor
#print axioms Web.redraw

end Diao.Paint
end
