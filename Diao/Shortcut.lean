module

public import Diao.Paint
public import TauCeti.Topology.Path.Basic
public import TauCeti.Topology.Path.Arc
import Mathlib.Analysis.Convex.PathConnected

/-!
Joining two accessible boundary points through an open face. Trim two
arcs at their first meeting before concatenating; no loop erasure for
arbitrary continuous paths is needed.
-/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao.Plot

open Surgery (Sphere)

variable {x y z : Sphere} {U W : Set Sphere}

def Reach (U : Set Sphere) (x y : Sphere) := x = y ∨ ∃ a : Path x y, Injective a ∧ range a ⊆ U

namespace Reach

theorem mono (h : Reach U x y) (sub : U ⊆ W) : Reach W x y := by
  rcases h with e|⟨a,i,r⟩
  · exact .inl e
  exact .inr ⟨a,i,r.trans sub⟩

theorem symm (h : Reach U x y) : Reach U y x := by
  rcases h with e|⟨a,i,r⟩
  · exact .inl e.symm
  exact .inr ⟨a.symm,Path.injective_symm_iff.mpr i,by rwa [a.symm_range]⟩

theorem suffix {a : Path y z} (inj : Injective a) (hx : x ∈ range a) : Reach (range a) x z := by
  rcases eq_or_ne x z with eq|ne
  · exact .inl eq
  obtain ⟨p,rfl,b,hb,sub,_⟩ := Path.exists_injective_path_range_subset_inter_eq_singleton
    (Path.injective_symm_iff.mpr inj) isClosed_singleton (show z ∉ {x} from ne.symm)
    ⟨x,by rwa [a.symm_range],rfl⟩
  rw [a.symm_range] at sub
  exact Reach.symm (.inr ⟨b,hb,sub⟩)

theorem trans (h : Reach U x y) (k : Reach U y z) : Reach U x z := by
  rcases h with rfl|⟨a,ia,ra⟩
  · exact k
  rcases k with rfl|⟨b,ib,rb⟩
  · exact .inr ⟨a,ia,ra⟩
  by_cases hx : x ∈ range b
  · exact (suffix ib hx).mono rb
  obtain ⟨t,ht,c,ic,rc,meet⟩ := Path.exists_injective_path_range_subset_inter_eq_singleton ia
    (isCompact_range b.continuous).isClosed hx ⟨y,a.target_mem_range,b.source_mem_range⟩
  rcases suffix ib ht with rfl|⟨d,id,rd⟩
  · exact .inr ⟨c,ic,rc.trans ra⟩
  have one : range c ∩ range d = {t} := subset_antisymm
    ((inter_subset_inter_right _ rd).trans meet.subset)
    (singleton_subset_iff.mpr ⟨c.target_mem_range,d.source_mem_range⟩)
  refine .inr ⟨_,Path.injective_trans ic id one,?_⟩
  rw [c.trans_range]; exact union_subset (rc.trans ra) (rd.trans rb)

end Reach

theorem other (x : Sphere) : ∃ y, y ≠ x := by
  obtain ⟨f,_,e⟩ := Paint.sky x
  exact ⟨f 0,e.subset (mem_range_self _)⟩

theorem near (op : IsOpen U) (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, Reach U x y := by
  obtain ⟨z,ne⟩ := other x
  obtain ⟨f,emb,ran⟩ := Paint.sky z
  obtain ⟨p,rfl⟩ := ran.symm.subset (show x ∈ {z}ᶜ from ne.symm)
  obtain ⟨r,hr,h⟩ := isOpen_iff.mp (op.preimage emb.continuous) p hx
  have hp := mem_ball_self (x := p) hr
  filter_upwards [(emb.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem f hp)]
    with _ hit
  obtain ⟨q,hq,rfl⟩ := hit
  rcases eq_or_ne p q with rfl|diff
  · exact .inl rfl
  refine .inr ⟨(Path.segment p q).map emb.continuous,
    emb.injective.comp ((AffineMap.lineMap_injective ℝ diff).comp Subtype.val_injective),?_⟩
  rw [Path.map_coe,range_comp,Path.range_segment]
  exact image_subset_iff.mpr (((convex_ball p r).segment_subset hp hq).trans h)

theorem open_reach (op : IsOpen U) (con : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U) :
    Reach U x y :=
  con.induction₂ (Reach U) (fun _ h => (near op h).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Reach.trans) (fun _ _ _ _ => Reach.symm) hx hy

def Access (U : Set Sphere) (x : Sphere) := ∃ a ∈ U, Reach (insert x U) x a

theorem connect (op : IsOpen U) (con : IsPreconnected U) (hx : Access U x) (hy : Access U y)
    (ne : x ≠ y) : ∃ a : Path x y, Injective a ∧ range a ⊆ insert x (insert y U) := by
  obtain ⟨p,hp,r⟩ := hx
  obtain ⟨q,hq,s⟩ := hy
  have l : insert x U ⊆ insert x (insert y U) := insert_subset_insert (subset_insert ..)
  have m := (open_reach op con hp hq).mono ((subset_insert _ _).trans l)
  exact (((r.mono l).trans m).trans (s.symm.mono (subset_insert ..))).resolve_left ne

#print axioms connect

end Diao.Plot
end
