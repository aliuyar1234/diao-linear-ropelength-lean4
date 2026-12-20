module

public import Diao.Edges
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Topology.Schoenflies.Disc

/-!
Remove the *whole* closed band about a cut, including any split windows.
The two complementary closures are disks with the prescribed boundary
coordinates. In particular this does not select just the component
containing a distinguished strand. There are no strands in the hypotheses.
-/

@[expose] public section

open Function Set Metric Topology Module

noncomputable section
namespace Diao.Surgery

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Rim := sphere (0 : Plane) 1
abbrev Disc := closedBall (0 : Plane) 1
abbrev Sphere := sphere (0 : Space) 1
abbrev Band := Rim × ℝ → Sphere

def rim (x : Rim) : Disc := ⟨x,sphere_subset_closedBall x.property⟩
def slice (b : Band) (s : ℝ) (x : Rim) := b (x,s)
def strip (b : Band) := b '' (univ ×ˢ Icc (-1) 1)

structure Cap (b : Band) (s : ℝ) (ray : Set ℝ) where
  disc : Disc → Sphere
  emb : IsClosedEmbedding disc
  match_rim : ∀ x, disc (rim x) = b (x,s)
  side : Set Sphere
  opened : IsOpen side
  fill : range disc = side ∪ range (slice b s)
  connected : IsPreconnected (range disc)
  inside : ∀ x t, b (x,t) ∈ side ↔ t ∈ ray

variable {b : Band} {s : ℝ} {R : Set ℝ}

theorem Cap.test (c : Cap b s R) (hb : Injective b) (x : Rim) (t : ℝ) :
    b (x,t) ∈ range c.disc ↔ t ∈ R ∨ t = s := by
  rw [c.fill,mem_union,c.inside]
  exact or_congr Iff.rfl ⟨fun ⟨_,e⟩ => (congrArg Prod.snd (hb e)).symm,by rintro rfl; exact ⟨x,rfl⟩⟩

private theorem dim : finrank ℝ Space = finrank ℝ Plane + 1 := by simp [Space,Plane]

private theorem shift (hb : IsOpenEmbedding b) (s : ℝ) :
    TauCeti.IsBicollar (slice b s) (fun p => b (p.1,p.2+s)) := by
  refine ⟨?_,fun x => by simp [slice]⟩
  exact hb.comp ((Homeomorph.refl Rim).prodCongr (Homeomorph.addRight s)).isOpenEmbedding

private theorem cap (hb : IsOpenEmbedding b) (U : Set Sphere) (ho : IsOpen U)
    (hc : IsConnected U) (y : Sphere) (hy : y ∉ range (slice b s))
    (he : connectedComponentIn (range (slice b s))ᶜ y = U)
    (ha : ∀ x t, b (x,t) ∈ U ↔ t ∈ R) : ∃ c : Cap b s R, c.side = U := by
  obtain ⟨g,emb,bdy,image,_⟩ := (shift hb s).exists_isClosedEmbedding_closedBall dim hy
  have cl := (shift hb s).closure_connectedComponentIn_compl_range dim hy
  rw [he] at image cl
  exact ⟨⟨g,emb,bdy,U,ho,image.trans cl,by rw [image]; exact hc.closure.2,ha⟩,rfl⟩

private theorem rim_point : Nonempty Rim :=
  (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

/-- The cut itself, including its two open sides and their collars. -/
theorem cut (hb : IsOpenEmbedding b) (s : ℝ) :
    ∃ (A : Cap b s (Iio s)) (B : Cap b s (Ioi s)), Disjoint A.side B.side ∧
      (range (slice b s))ᶜ = A.side ∪ B.side := by
  obtain ⟨V,U,hv,hu,dis,part,cv,cu,pos,neg,ev,eu⟩ :=
    (shift hb s).exists_connectedComponentIn_eq dim (by simp [Plane])
  have plus (x : Rim) (t : ℝ) (ht : s < t) : b (x,t) ∈ V := by
    have h := pos (show (x,t-s) ∈ univ ×ˢ Ioi 0 from ⟨trivial,sub_pos.mpr ht⟩)
    simpa using h
  have minus (x : Rim) (t : ℝ) (ht : t < s) : b (x,t) ∈ U := by
    have h := neg (show (x,t-s) ∈ univ ×ˢ Iio 0 from ⟨trivial,sub_neg.mpr ht⟩)
    simpa using h
  have off (x : Rim) : b (x,s) ∉ V ∪ U := fun h => (part.symm.subset h) ⟨x,rfl⟩
  obtain ⟨x⟩ := rim_point
  obtain ⟨A,ea⟩ := cap (s := s) (R := Iio s) hb U hu cu.isConnected _
    (part.symm.subset (.inr (minus x (s-1) (by linarith))))
    (eu _ (minus x (s-1) (by linarith))) (by
      refine fun z t => ⟨fun h => ?_,minus z t⟩
      rcases lt_trichotomy t s with lt|rfl|lt
      · exact lt
      · exact (off z (.inr h)).elim
      exact (disjoint_left.mp dis (plus _ _ lt) h).elim)
  obtain ⟨B,eb⟩ := cap (s := s) (R := Ioi s) hb V hv cv.isConnected _
    (part.symm.subset (.inl (plus x (s+1) (by linarith))))
    (ev _ (plus x (s+1) (by linarith))) (by
      refine fun z t => ⟨fun h => ?_,plus z t⟩
      rcases lt_trichotomy s t with lt|rfl|lt
      · exact lt
      · exact (off z (.inl h)).elim
      exact (disjoint_left.mp dis h (minus _ _ lt)).elim)
  exact ⟨A,B,by rw [ea,eb]; exact dis.symm,by rw [ea,eb,union_comm]; exact part⟩

structure Division (b : Band) where
  left : Cap b (-1) (Iio (-1))
  right : Cap b 1 (Ioi 1)
  separate : Disjoint (range left.disc) (range right.disc)
  cover : range left.disc ∪ range right.disc ∪ strip b = univ

/-- The two outside disks are disjoint and nothing remains between them
except the designated annulus. The inverse construction uses this for
the two *different* rim parametrizations on the notched sides. -/
theorem divide (hb : IsOpenEmbedding b) : Nonempty (Division b) := by
  obtain ⟨A,_,_,_⟩ := cut hb (-1)
  obtain ⟨_,B,_,_⟩ := cut hb 1
  obtain ⟨x⟩ := rim_point
  have sep : Disjoint (range A.disc) (range B.disc) := by
    have sub : range B.disc ⊆ A.side ∪ (range A.disc)ᶜ := by
      intro y hy
      by_cases h : y ∈ range A.disc
      · rw [A.fill] at h
        rcases h with h|⟨z,rfl⟩
        · exact .inl h
        have h := (B.test hb.injective z (-1)).mp hy
        norm_num at h
      exact .inr h
    have no : Disjoint (range A.disc)ᶜ A.side := by
      rw [A.fill]; exact disjoint_compl_left.mono_right subset_union_left
    have ext : b (x,1) ∈ range B.disc ∩ (range A.disc)ᶜ := by
      rw [mem_inter_iff,mem_compl_iff,A.test hb.injective,B.test hb.injective]
      norm_num
    exact subset_compl_iff_disjoint_left.mp (B.connected.subset_left_of_subset_union
      A.emb.isClosed_range.isOpen_compl A.opened no (sub.trans_eq (union_comm _ _)) ⟨_,ext⟩)
  have eq : range A.disc ∪ range B.disc ∪ strip b = A.side ∪ B.side ∪ range b := by
    rw [A.fill,B.fill]
    ext y
    constructor
    · rintro ((h|h)|h)
      · rcases h with h|⟨z,rfl⟩
        · exact .inl (.inl h)
        exact .inr ⟨(z,-1),rfl⟩
      · rcases h with h|⟨z,rfl⟩
        · exact .inl (.inr h)
        exact .inr ⟨(z,1),rfl⟩
      exact .inr (image_subset_range _ _ h)
    rintro ((h|h)|⟨⟨z,t⟩,rfl⟩)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inr (.inl h))
    rcases lt_or_ge t (-1) with lt|lo
    · exact .inl (.inl (.inl ((A.inside z t).mpr lt)))
    rcases lt_or_ge 1 t with lt|hi
    · exact .inl (.inr (.inl ((B.inside z t).mpr lt)))
    exact .inr ⟨(z,t),⟨trivial,lo,hi⟩,rfl⟩
  let _ : PreconnectedSpace Sphere := Subtype.preconnectedSpace
    (isConnected_sphere (by rw [← finrank_eq_rank]; simp [Space]) 0 zero_le_one).2
  have compact : IsCompact (strip b) := (isCompact_univ.prod isCompact_Icc).image hb.continuous
  have closed := (A.emb.isClosed_range.union B.emb.isClosed_range).union compact.isClosed
  have opened := (A.opened.union B.opened).union hb.isOpen_range
  refine ⟨A,B,sep,IsClopen.eq_univ ⟨closed,eq.symm ▸ opened⟩ ?_⟩
  exact ⟨_,.inl (.inl (mem_range_self (rim x)))⟩

#print axioms cut
#print axioms divide

end Diao.Surgery
end
