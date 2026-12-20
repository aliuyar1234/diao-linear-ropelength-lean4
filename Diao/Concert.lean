module

public import Diao.Counter
public import Diao.Opening

/-! Embed the entire panel at once, including the disjoint annuli of
windows missed by the seam. Read the three probes via degree-one lifts. -/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Material
open Surgery (Sphere)

variable {D : Diagram} {g : D.Guard}

theorem picture_of_letters {m : ℕ} {f : Gate → Material g} (s : Score (widths f) m)
    (v : s.Panel → Sphere) (emb : IsEmbedding v)
    (over : (f (some false)).U ∪ (f (some true)).U ∪ range v = (f none).U)
    (narrow : ∀ b, Disjoint (interior (f (some b)).U) (range v))
    (ink : ∀ x, v x ∈ D.upper '' D.knot ↔ x ∈ s.tracks)
    (rim : ∀ i, range (v ∘ s.flatten ∘ s.point i) = (f (s.gate i)).rim (s.serial i))
    (letters : ∀ i, Letter (v ∘ s.flatten ∘ s.point i) (f (s.gate i)).r (s.rank i) (s.dial i)) :
    Nonempty (Picture f s) := by
  refine ⟨v,emb,over,narrow,ink,fun i => ?_,fun i => (letters i).1,fun i => ?_⟩
  · rw [s.outline_eq,← range_comp]; exact rim i
  obtain ⟨a,inc,lt,hit⟩ := s.orient i
  obtain ⟨b,inc',lap,read⟩ := (letters i).2
  refine ⟨b (a (-1/2)),b (a (-3/8)),b (a (-1/4)),inc' (inc (by norm_num)),
    inc' (inc (by norm_num)),(inc' lt).trans_eq (lap _),?_⟩
  rw [← hit,← hit,← hit]
  exact ⟨read _,read _,read _⟩

namespace Caps.Route.Slice.Stage.Children

variable {p : Material g} {C : Caps p} {q : ℕ} {R : C.Route q} {r : ℝ}
  {L : R.Slice r} {S : L.Stage} (Y : S.Children) (k : S.Starts)

def pan : (Y.score k).Panel → Sphere := Sum.elim S.deck (fun z => L.ann (R.list z.1) z.2)

lemma pan_emb : IsEmbedding (Y.pan k) := by
  let s := Y.score k
  obtain ⟨u,_⟩ := s.unroll
  let _ := s.compact_surface
  let _ : CompactSpace s.Board := u.compactSpace
  let _ : CompactSpace s.Panel := s.flatten.compactSpace
  have c : Continuous (Y.pan k) := S.deck_emb.continuous.sumElim
    (continuous_sigma_iff.mpr fun _ => L.ann_cont _)
  refine (c.isClosedEmbedding (S.deck_emb.injective.sumElim ?_ ?_)).isEmbedding
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    change L.ann (R.list i) x = L.ann (R.list j) y at h
    obtain rfl : i = j := by
      by_contra e
      have a := (L.ann_range (R.list i)).subset (mem_range_self x)
      rw [h] at a
      exact disjoint_left.mp (L.wide_apart (R.list.injective.ne e)) a.1
        ((L.ann_range (R.list j)).subset (mem_range_self y)).1
    exact congrArg (Sigma.mk i) (L.ann_inj _ h)
  rintro x ⟨i,y⟩ h
  have a := S.deck_range.subset (mem_range_self x)
  rw [h] at a
  exact disjoint_left.mp (L.free _) ((L.ann_range (R.list i)).subset (mem_range_self y)).1 a

lemma pan_range : range (Y.pan k) = L.s.H ⁻¹' L.strip := by
  rw [strip,preimage_union,preimage_iUnion,← S.deck_range]
  simp_rw [← L.ann_range]
  ext x
  constructor
  · rintro ⟨a|⟨i,y⟩,rfl⟩
    · exact .inl ⟨a,rfl⟩
    exact .inr (mem_iUnion.mpr ⟨R.list i,y,rfl⟩)
  rintro (⟨a,rfl⟩|h)
  · exact ⟨.inl a,rfl⟩
  obtain ⟨j,y,rfl⟩ := mem_iUnion.mp h
  obtain ⟨i,rfl⟩ := R.list.surjective j
  exact ⟨.inr ⟨i,y⟩,rfl⟩

lemma pan_ink (x) : Y.pan k x ∈ D.upper '' D.knot ↔ x ∈ (Y.score k).tracks := by
  rcases x with a|⟨i,y⟩
  · exact S.deck_ink a
  exact L.ann_path _ y

lemma pan_rim (i : (Y.score k).PortID) :
    range (Y.pan k ∘ (Y.score k).flatten ∘ (Y.score k).point i) =
      (Y.f ((Y.score k).gate i)).rim ((Y.score k).serial i) := by
  rcases i with (b|a)|⟨l,_|_⟩
  · exact (S.long_range b).trans (Y.rim b none _ rfl).symm
  · obtain ⟨j,rfl⟩ := S.slots.surjective a
    have e : (Y.score k).serial (.inl (.inr (S.slots j))) = j.val :=
      Fin.ext (congrArg (fun t : R.Fork => t.val.val) (S.slots.symm_apply_apply j))
    rw [e]; exact S.short_range j
  · exact (congrArg range (funext (L.ann_new (R.list l)))).trans
      ((wide_rim (L := L) (R.list l)).trans (Y.rim _ (some (R.berth (R.list l))) _ rfl).symm)
  exact (congrArg range (funext (L.ann_old (R.list l)))).trans (p.names (R.list l)).full

theorem picture (start : ∀ i, Letter (S.circle (.inr i)) p.r (S.slots.symm i).val.val
    (clock false (k i))) : Nonempty (Picture Y.f (Y.score k)) := by
  refine picture_of_letters _ (Y.pan k) (Y.pan_emb k) ?_ ?_ (Y.pan_ink k) (Y.pan_rim k) ?_
  · change (Y.w false).U ∪ (Y.w true).U ∪ _ = p.U
    rw [Y.child,Y.child,Y.pan_range]; exact L.over
  · intro b
    change Disjoint (interior (Y.w b).U) _
    rw [Y.child,Y.pan_range]; exact L.narrow _
  rintro ((b|a)|⟨l,_|_⟩)
  · refine Letter.exact fun z => ?_
    change (Y.w b).r (R.ticket b none) (S.circle (.inl b) z) ⟨S.lengthAt b,clock b 0 z⟩
    rw [← S.long_at b z]; exact Y.labels b none _
  · exact start a
  · refine Letter.exact fun z => ?_
    let j := R.list l
    change (Y.w (R.side j)).r (R.ticket _ (some (R.berth j))) (L.ann j (z,Bypass.atEnd false)) ⟨p.n j,z⟩
    rw [L.ann_new j z]; exact Y.labels _ (some (R.berth j)) _
  refine Letter.exact fun z => ?_
  exact ((p.names (R.list l)).names _ _).mpr ⟨z,L.ann_old _ z,rfl⟩

theorem opened (pic : Picture Y.f (Y.score k)) : Opened p (Y.w false) (Y.w true) q := by
  constructor
  · rw [Y.child,Y.child]; exact L.disjoint
  · intro x h
    rw [active,active,Y.child,Y.child]
    exact (L.partition h).imp (fun u => ⟨h.1,u⟩) (fun u => ⟨h.1,u⟩)
  rw [← Y.triple_eq]
  exact ⟨_,Y.score k,Y.through k,⟨pic⟩⟩

#print axioms picture
#print axioms opened

end Caps.Route.Slice.Stage.Children
end Diao.Material
end
