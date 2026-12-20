module

public import Diao.Avenue

/-!
Glue the three banks to a central carrier. The fitting test is equality
of the sections as sets at each depth, plus equality of the marks. The
coordinate change along each ring is determined by these equations.
-/

@[expose] public section

open Set hiding center
open Function Topology

noncomputable section
namespace Diao

open Gate Rack

structure Concourse {D w : ℝ} {X : Type} [TopologicalSpace X]
    (s : Gate → Set X) (K : Set X) (r : ∀ g, Avenue D w g) where
  block : X × Depth → Space
  emb : IsClosedEmbedding block
  inside : range block ⊆ court D w
  pipes : Pipes ((fun x => block (x,center)) '' K)
  straight : Collared D w ((fun x => block (x,center)) '' K)
  fit : ∀ g u, (fun p => block (p,u)) '' s g = range (fun x => (r g).ride ((x,0),u))
  marks : ∀ g, lip D w g ((fun x => block (x,center)) '' K) = lip D w g (r g).wire

namespace Concourse

variable {D w : ℝ} {X : Type} [TopologicalSpace X] {s : Gate → Set X} {K : Set X}
  {r : ∀ g, Avenue D w g} (c : Concourse s K r)

def bare := (fun x => c.block (x,center)) '' K

lemma big (r : ∀ g, Avenue D w g) : 4 ≤ D := by linarith [(r none).large,(r none).wide]

theorem ports (g) (p : s g) (u) : ∃ x, (r g).ride ((x,0),u) = c.block (p,u) :=
  (c.fit g u).subset (mem_image_of_mem _ p.property)

def read (g) (p : s g) (u) := (c.ports g p u).choose

lemma meet (g) (p : s g) (u) : (r g).ride ((c.read g p u,0),u) = c.block (p,u) :=
  (c.ports g p u).choose_spec

lemma bij (g u) : Bijective (fun p => c.read g p u) := by
  constructor
  · intro p q e
    have h := c.meet g p u
    dsimp only at e
    rw [e,c.meet] at h
    exact Subtype.ext (Prod.mk.inj (c.emb.injective h.symm)).1
  intro x
  obtain ⟨p,hp,eq⟩ := (c.fit g u).symm.subset (mem_range_self x)
  exact ⟨⟨p,hp⟩,(Prod.mk.inj (Prod.mk.inj ((r g).embedded.injective
    ((c.meet g ⟨p,hp⟩ u).trans eq))).1).1⟩

lemma cont (g) : Continuous (uncurry (c.read g)) := by
  let f (x : s g × Depth) := ((c.read g x.1 x.2, (0:unitInterval)),x.2)
  have cf : Continuous f := by
    rw [(r g).embedded.isEmbedding.continuous_iff]
    have eq : (r g).ride ∘ f = c.block ∘ Prod.map Subtype.val id := funext fun p => c.meet _ _ _
    rw [eq]; exact c.emb.continuous.comp (continuous_subtypeVal.prodMap continuous_id)
  exact cf.fst.fst

theorem matched (g) (p : s g) : (r g).lines (c.read g p center) ↔ p.val ∈ K := by
  let x := c.read g p center
  have e : put D w g ((r g).start x center) 0 = c.block (p,center) :=
    ((r g).zero x center).symm.trans (c.meet g p center)
  constructor
  · intro hx
    have mark := (r g).marks.symm.subset (mem_image_of_mem _ hx)
    obtain ⟨y,hy,eq⟩ := ((c.marks g).symm.subset mark).2
    exact (Prod.mk.inj (c.emb.injective (eq.trans e))).1 ▸ hy
  intro hp
  obtain ⟨q,eq,_,_,l⟩ := (r g).inside x 0 center
  rw [(r g).zero] at eq
  obtain rfl := (same eq).1
  have h : (r g).start x center ∈ lip D w g c.bare :=
    ⟨l.loosen (by linarith [big r]),p,hp,e.symm⟩
  obtain ⟨y,hy,f⟩ := (r g).marks.subset ((c.marks g).subset h)
  change (r g).start y center = (r g).start x center at f
  have same : (r g).ride ((y,0),center) = (r g).ride ((x,0),center) := by
    rw [(r g).zero,(r g).zero,f]
  change (r g).lines x
  exact (Prod.mk.inj (Prod.mk.inj ((r g).embedded.injective same)).1).1 ▸ (show (r g).lines y from hy)

def mount : Flanges.Mount s where
  block := ⟨_,c.emb.continuous⟩
  tail g := ⟨fun y => (r g).ride ((c.read g y.1.1 y.2,y.1.2),y.2),
    (r g).embedded.continuous.comp ((((c.cont g).comp (continuous_fst.fst.prodMk
      continuous_snd)).prodMk continuous_fst.snd).prodMk continuous_snd)⟩
  core := c.emb.injective
  straight g := by
    rintro ⟨⟨p,t⟩,u⟩ ⟨⟨q,v⟩,a⟩ h
    have eq : ((c.read g p u,t),u) = ((c.read g q a,v),a) := (r g).embedded.injective h
    obtain ⟨b,rfl⟩ := Prod.mk.inj eq
    exact Prod.ext (Prod.ext ((c.bij g u).1 (Prod.mk.inj b).1) (Prod.mk.inj b).2) rfl
  join := c.meet
  stop g p t u h := by
    have mem : (r g).ride ((c.read g p u,t),u) ∈ range c.block ∩ range (r g).ride :=
      ⟨h,mem_range_self _⟩
    rw [contact (big r) c.inside (r g).outer] at mem
    obtain ⟨q,_,e⟩ := mem
    apply mix_inj (r g).pos
    rw [show mix 0 (r g).span 0 = 0 by simp [mix]]
    exact (same (e.trans ((r g).position _ _ _))).2.symm
  separate g h ne x y eq := by
    have dist := (r g).outer.gap (r h).outer (big r) ne _
      (mem_range_self ((c.read g x.1.1 x.2,x.1.2),x.2)) _
      (mem_range_self ((c.read h y.1.1 y.2,y.1.2),y.2))
    exact zero_lt_one.not_ge (dist.trans_eq (dist_eq_zero.mpr eq))

include c in
theorem compact_socket (g) : CompactSpace (s g) := by
  have h := (c.fit g center).symm ▸ isCompact_range ((r g).embedded.continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))
  have e : IsEmbedding (fun p => c.block (p,center)) :=
    c.emb.isEmbedding.comp (isEmbedding_prodMkLeft center)
  exact isCompact_iff_compactSpace.mp (e.isCompact_iff.mpr h)

theorem embedded [CompactSpace X] : IsClosedEmbedding c.mount.sew := by
  let _ := c.compact_socket
  exact c.mount.embedded

theorem area : range c.mount.sew = range c.block ∪ ⋃ g, range (r g).ride := by
  rw [c.mount.range_sew]
  congr 1
  apply iUnion_congr
  intro g
  ext y
  constructor
  · rintro ⟨x,rfl⟩; exact mem_range_self ((c.read g x.1.1 x.2,x.1.2),x.2)
  rintro ⟨⟨⟨x,t⟩,u⟩,rfl⟩
  obtain ⟨p,ep⟩ := (c.bij g u).2 x
  exact ⟨((p,t),u),congrArg (fun q => (r g).ride ((q,t),u)) ep⟩

theorem trace : (fun x => c.mount.sew (x,center)) '' Flanges.extend s K =
    c.bare ∪ ⋃ g, (r g).wire := by
  rw [Flanges.Mount.trace]
  congr 1
  apply iUnion_congr
  intro g
  ext y
  constructor
  · rintro ⟨⟨p,t⟩,hp,rfl⟩
    exact ⟨(c.read g p center,t),(c.matched g p).mpr hp,rfl⟩
  rintro ⟨⟨x,t⟩,hx,rfl⟩
  obtain ⟨p,e⟩ := (c.bij g center).2 x
  dsimp only at e; subst x
  exact ⟨(p,t),(c.matched g p).mp hx,rfl⟩

theorem controlled : Pipes ((fun x => c.mount.sew (x,center)) '' Flanges.extend s K) := by
  rw [c.trace]
  exact three (big r) (by rintro _ ⟨p,_,rfl⟩; exact c.inside (mem_range_self (p,center)))
    c.straight c.pipes (fun g => (r g).outer.mono (r g).sub) (fun g => (r g).first)
    (fun g => (r g).pipes) c.marks (fun g => (r g).spaced)

end Concourse

#print axioms Concourse.embedded
#print axioms Concourse.area
#print axioms Concourse.trace
#print axioms Concourse.controlled

end Diao
end
