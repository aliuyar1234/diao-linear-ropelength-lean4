module

public import Diao.Shortcut
public import TauCeti.Topology.JordanCurve.Path
import TauCeti.Topology.JordanCurve.Separation
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Normed.Module.Connected

/-!
A finite set cannot disconnect a sphere, even locally at a vertex.
The complement of an embedded arc is connected as well, by the plane
nonseparation theorem in a chart omitting any point outside the arc.
-/

@[expose] public section

open Set Function Topology Metric TauCeti

noncomputable section
namespace Diao.Plot

open Surgery (Sphere Plane)

variable {x y z : Sphere} {U : Set Sphere}

theorem puncture (h : U ∈ 𝓝 x) : ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}) :=
  exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source
    (Module.one_lt_rank_of_one_lt_finrank (by simp [Plane] : 1 < Module.finrank ℝ Plane))
    (chartAt Plane x) (mem_chart_source _ _) h

theorem dense_except (x : Sphere) : Dense {x}ᶜ := by
  intro y
  rcases eq_or_ne y x with rfl|ne
  · rw [_root_.mem_closure_iff]
    intro W op m
    obtain ⟨V,_,sub,⟨p,pv,ne⟩,_⟩ := puncture (op.mem_nhds m)
    exact ⟨p,sub pv,ne⟩
  exact subset_closure ne

theorem connected (x : Sphere) : IsConnected (univ : Set Sphere) := by
  obtain ⟨f,emb,ran⟩ := Paint.sky x
  have con := isConnected_range emb.continuous
  rw [ran] at con
  exact con.subset_closure (subset_univ _) (dense_except x).closure_eq.symm.subset

theorem finite_off (fin : U.Finite) (nonempty : U.Nonempty) : IsConnected Uᶜ := by
  obtain ⟨p,hp⟩ := nonempty
  obtain ⟨f,emb,ran⟩ := Paint.sky p
  have s := (fin.preimage emb.injective.injOn).countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
  have c := s.image f emb.continuous.continuousOn
  rwa [← preimage_compl,image_preimage_eq_inter_range,ran,
    inter_eq_self_of_subset_left (compl_subset_compl.mpr (singleton_subset_iff.mpr hp))] at c

theorem outside (j : IsJordanCurve U) : ∃ p, p ∉ U := by
  by_contra! all
  obtain ⟨x,hx,y,hy,ne⟩ := Set.not_subsingleton_iff.mp j.not_subsingleton
  have h := j.not_isPreconnected_sdiff_pair hx hy ne
  rw [eq_univ_of_forall all,← compl_eq_univ_sdiff] at h
  exact h (finite_off (finite_singleton y |>.insert x) ⟨x,.inl rfl⟩).2

theorem arc_off {a : Path x y} (ha : Injective a) (off : z ∉ range a) :
    IsConnected (range a)ᶜ := by
  obtain ⟨f,emb,ran⟩ := Paint.sky z
  let b := invFun f ∘ a
  have back : f ∘ b = a := funext fun t => invFun_eq (ran.symm.subset
    (show a t ∈ {z}ᶜ from fun h => off ⟨t,h⟩))
  have co : Continuous b := emb.isEmbedding.continuous_iff.mpr (by rw [back]; exact a.continuous)
  let p : Path (b 0) (b 1) := ⟨⟨b,co⟩,rfl,rfl⟩
  have inj : Injective p := Injective.of_comp (show Injective (f ∘ b) by rwa [back])
  have pre : f ⁻¹' (range a)ᶜ = (range p)ᶜ := by
    rw [← back,range_comp,preimage_compl,preimage_image_eq _ emb.injective]; rfl
  have con := (p.isConnected_compl_range_of_injective inj).image f emb.continuous.continuousOn
  rw [← pre,image_preimage_eq_inter_range,ran] at con
  refine con.subset_closure inter_subset_left ?_
  have c := (isCompact_range a.continuous).isClosed.isOpen_compl.inter_closure
    (t := ({z} : Set Sphere)ᶜ)
  rwa [(dense_except z).closure_eq,inter_univ] at c

#print axioms finite_off
#print axioms arc_off

end Diao.Plot
end
