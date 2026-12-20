module

public import Diao.Region
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies

/-! The Jordan theorem on the diagram sphere, with a prescribed exterior point. -/

@[expose] public section

open Set Function Topology Metric TauCeti

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)

variable {J U V W : Set Sphere} {x : Sphere}

theorem round_chart (h : IsJordanCurve J) (out : x ∉ J) :
    ∃ f : ℂ → Sphere, IsOpenEmbedding f ∧ range f = {x}ᶜ ∧ f '' sphere 0 1 = J := by
  obtain ⟨k,emb,r⟩ := Paint.sky x
  have back : k '' (k ⁻¹' J) = J := by
    rw [image_preimage_eq_inter_range,r]
    exact inter_eq_self_of_subset_left (fun _ m e => out (e ▸ m))
  have comp : IsCompact (k ⁻¹' J) := emb.isEmbedding.isCompact_iff.mpr (by rw [back]; exact h.isCompact)
  have j := IsJordanCurve.of_image comp emb.continuous.continuousOn emb.injective.injOn
    (by rw [back]; exact h)
  obtain ⟨p⟩ := isJordanCurve_iff.mp (isJordanCurve_sphere 0 one_pos)
  obtain ⟨q⟩ := isJordanCurve_iff.mp j
  obtain ⟨e,_,eq,_⟩ := (p.trans q.symm).exists_homeomorph_sphere_eq
  exact ⟨k ∘ e,emb.comp e.isOpenEmbedding,(e.surjective.range_comp _).trans r,
    by rw [image_comp,eq,back]⟩

structure Shores (J U V : Set Sphere) : Prop where
  left : Region J U
  right : Region J V
  first : frontier U = J
  second : frontier V = J
  apart : Disjoint U V
  full : Jᶜ ⊆ U ∪ V

theorem shores (h : IsJordanCurve J) (out : x ∉ J) : ∃ U V, Shores J U V ∧ x ∈ V := by
  obtain ⟨f,emb,r,b⟩ := round_chart h out
  let M := closedBall (0:ℂ) 1
  let U := f '' ball 0 1
  let T := f '' M
  have cl : IsClosed T := ((isCompact_closedBall _ _).image emb.continuous).isClosed
  have op : IsOpen U := emb.isOpenMap _ isOpen_ball
  have cu : IsConnected U := (isConnected_ball one_pos).image _ emb.continuous.continuousOn
  have eq : closure U = T := by
    refine subset_antisymm (closure_minimal (image_mono ball_subset_closedBall) cl) ?_
    have k := image_closure_subset_closure_image (s := ball 0 1) emb.continuous
    rwa [closure_ball _ one_ne_zero] at k
  have int : interior T = U := by
    refine subset_antisymm ?_ (interior_maximal (image_mono ball_subset_closedBall) op)
    intro y hy
    obtain ⟨p,_,rfl⟩ := show y ∈ f '' M from interior_subset hy
    have m : p ∈ f ⁻¹' interior (f '' M) := hy
    rw [emb.isOpenMap.preimage_interior_eq_interior_preimage emb.continuous,
      preimage_image_eq _ emb.injective,show M = _ from rfl,interior_closedBall _ one_ne_zero] at m
    exact mem_image_of_mem _ m
  have bd : T \ U = J := by
    rw [← b,← frontier_closedBall _ one_ne_zero,frontier,
      isClosed_closedBall.closure_eq,interior_closedBall _ one_ne_zero,image_sdiff emb.injective]
  have a : frontier U = J := by rw [op.frontier_eq,eq,bd]
  have c : frontier Tᶜ = J := by rw [frontier_compl,frontier,cl.closure_eq,int,bd]
  have k := (isPathConnected_compl_closedBall (E := ℂ)
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0 1).isConnected.image f
      emb.continuous.continuousOn
  rw [compl_eq_univ_sdiff,image_sdiff emb.injective,image_univ,r] at k
  have cv : IsConnected Tᶜ := by
    refine k.subset_closure (fun _ m => m.2) ?_
    change Tᶜ ⊆ closure ({x}ᶜ ∩ Tᶜ)
    have l := cl.isOpen_compl.inter_closure (t := ({x} : Set Sphere)ᶜ)
    rwa [(dense_except x).closure_eq,inter_univ,inter_comm] at l
  have reg {W} (o : IsOpen W) (con : IsConnected W) (g : frontier W = J) : Region J W :=
    ⟨o,con,fun _ m z => (g.symm.subset z).2 (o.interior_eq.symm.subset m),g.subset⟩
  refine ⟨U,Tᶜ,⟨reg op cu a,reg cl.isOpen_compl cv c,a,c,
    disjoint_compl_right_iff_subset.mpr (int ▸ interior_subset),?_⟩,?_⟩
  · exact fun _ m => or_iff_not_imp_left.mpr fun n t => m (bd.subset ⟨t,n⟩)
  exact fun m => r.subset (image_subset_range _ _ m) rfl

theorem Region.all (h : IsJordanCurve J) (u : Region J U) : frontier U = J := by
  obtain ⟨x,hx⟩ := u.con.1
  obtain ⟨V,W,k,hw⟩ := shores h (u.off hx)
  rw [u.eq k.right ⟨x,hx,hw⟩,k.second]

theorem opposite (h : IsJordanCurve J) (c : IsConnected W) (off : W ⊆ Jᶜ) :
    ∃ U, Region J U ∧ frontier U = J ∧ Disjoint W U := by
  obtain ⟨x,hx⟩ := c.1
  obtain ⟨U,V,k,hv⟩ := shores h (off hx)
  exact ⟨U,k.left,k.first,k.apart.symm.mono_left (k.right.absorb c.2 off ⟨_,hx,hv⟩)⟩

#print axioms shores
#print axioms opposite

end Diao.Plot
end
