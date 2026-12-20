module

public import Diao.Beads

/-!
An intrinsic collar can absorb an added flange. At time zero move the
whole surface inwards; during the rest of the motion use only the
boundary. The marked subset is a product there. Sockets may group any
number of distinct boundary components, including zero.
-/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao

variable {I X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {F K : Set X} {G L : Set Y}

structure Recess (F K : Set X) where
  slide : X → unitInterval → X
  cont : Continuous (uncurry slide)
  last : ∀ x, slide x 1 = x
  ink : ∀ x t, slide x t ∈ K ↔ x ∈ K
  unique : ∀ x y t u, (x ∈ F ∨ t = 0) → (y ∈ F ∨ u = 0) →
    slide x t = slide y u → x = y ∧ t = u
  full : ∀ z, ∃ x t, (x ∈ F ∨ t = 0) ∧ slide x t = z

namespace Recess

def sum (a : Recess F K) (b : Recess G L) :
    Recess {z | Sum.elim (· ∈ F) (· ∈ G) z} {z | Sum.elim (· ∈ K) (· ∈ L) z} where
  slide := Sum.elim (fun x t => .inl (a.slide x t)) (fun y t => .inr (b.slide y t))
  cont := by
    let v : C(X ⊕ Y,C(unitInterval,X ⊕ Y)) :=
      ⟨Sum.elim (ContinuousMap.mk _ (continuous_inl.comp a.cont)).curry
        (ContinuousMap.mk _ (continuous_inr.comp b.cont)).curry,
        Continuous.sumElim (by fun_prop) (by fun_prop)⟩
    exact v.uncurry.continuous.congr (by rintro ⟨_|_,t⟩ <;> rfl)
  last := by rintro (x|y); exact congrArg _ (a.last x); exact congrArg _ (b.last y)
  ink := by rintro (x|y) t; exact a.ink x t; exact b.ink y t
  unique := by
    rintro (x|x) (y|y) t u hx hy eq
    · exact (a.unique x y t u hx hy (Sum.inl.inj eq)).imp_left (congrArg _)
    · cases eq
    · cases eq
    exact (b.unique x y t u hx hy (Sum.inr.inj eq)).imp_left (congrArg _)
  full := by
    rintro (x|y)
    · obtain ⟨p,t,m,e⟩ := a.full x; exact ⟨.inl p,t,m,congrArg _ e⟩
    obtain ⟨p,t,m,e⟩ := b.full y; exact ⟨.inr p,t,m,congrArg _ e⟩

def sigma {Z : I → Type} [∀ i, TopologicalSpace (Z i)] {A B : ∀ i, Set (Z i)}
    (a : ∀ i, Recess (A i) (B i)) :
    Recess {z : Σ i, Z i | z.2 ∈ A z.1} {z | z.2 ∈ B z.1} where
  slide z t := ⟨z.1,(a z.1).slide z.2 t⟩
  cont := by
    let v : C(Σ i, Z i,C(unitInterval,Σ i, Z i)) :=
      ⟨fun z => (ContinuousMap.mk _ (continuous_sigmaMk.comp (a z.1).cont)).curry z.2,
        continuous_sigma_iff.mpr fun i =>
          (ContinuousMap.mk _ (continuous_sigmaMk.comp (a i).cont)).curry.continuous⟩
    exact v.uncurry.continuous
  last z := congrArg (Sigma.mk _) ((a z.1).last z.2)
  ink z := (a z.1).ink z.2
  unique := by
    rintro ⟨i,x⟩ ⟨j,y⟩ t u hx hy eq
    obtain rfl : i = j := (Sigma.mk.inj eq).1
    exact ((a i).unique x y t u hx hy (sigma_mk_injective eq)).imp_left (congrArg _)
  full := by
    rintro ⟨i,x⟩
    obtain ⟨p,t,m,e⟩ := (a i).full x
    exact ⟨⟨i,p⟩,t,m,congrArg (Sigma.mk i) e⟩

open Flanges

variable (a : Recess F K) {s : I → Set Y} (e : Y ≃ₜ X)

private def feed : Stock s → X × unitInterval :=
  Sum.elim (fun y => (e y,0)) (fun q => (e q.2.1,q.2.2))

private theorem feed_cont : Continuous (feed (s := s) e) :=
  (e.continuous.prodMk continuous_const).sumElim (continuous_sigma_iff.mpr fun _ =>
    (e.continuous.comp continuous_fst.subtypeVal).prodMk continuous_snd)

private theorem agrees (x y : Stock s) (h : Weld s x y) : feed e x = feed e y := by cases h; rfl

private theorem identify (dis : Pairwise fun i j => Disjoint (s i) (s j))
    (x y : Stock s) (h : feed e x = feed e y) :
    Quot.mk (Weld s) x = Quot.mk (Weld s) y := by
  rcases x with x|⟨i,p,t⟩ <;> rcases y with y|⟨j,q,u⟩
  · exact congrArg (base s) (e.injective (Prod.mk.inj h).1)
  · obtain ⟨b,rfl⟩ := Prod.mk.inj h
    exact (congrArg (base s) (e.injective b)).trans (zero s j q).symm
  · obtain ⟨b,rfl⟩ := Prod.mk.inj h
    exact (zero s i p).trans (congrArg (base s) (e.injective b))
  obtain ⟨b,rfl⟩ := Prod.mk.inj h
  have eq : p.val = q.val := e.injective b
  obtain rfl : i = j := by_contra fun ne => disjoint_left.mp (dis ne) p.property (eq.symm ▸ q.property)
  exact congrArg (fun r => collar s i r t) (Subtype.ext eq)

include a in
theorem absorb [T2Space X] [CompactSpace (Surface s)]
    (dis : Pairwise fun i j => Disjoint (s i) (s j))
    (rim : ∀ y, e y ∈ F ↔ ∃ i, y ∈ s i) (mark : ∀ y, e y ∈ K ↔ y ∈ L) :
    ∃ d : Surface s ≃ₜ X, (∀ z, d z ∈ K ↔ z ∈ extend s L) ∧
      ∀ i p, d (collar s i p 1) = e p := by
  let v : Surface s → X × unitInterval := Quot.lift (feed e) (agrees e)
  let f := uncurry a.slide ∘ v
  have cf : Continuous f := a.cont.comp (continuous_quot_lift (agrees e) (feed_cont e))
  have good (q : Stock s) : (feed e q).1 ∈ F ∨ (feed e q).2 = 0 := by
    rcases q with y|⟨i,p,t⟩
    · exact .inr rfl
    exact .inl ((rim p).mpr ⟨i,p.property⟩)
  have bf : Bijective f := by
    constructor
    · intro x y
      induction x using Quot.inductionOn with | _ x =>
      induction y using Quot.inductionOn with | _ y =>
      intro h
      obtain ⟨m,n⟩ := a.unique _ _ _ _ (good x) (good y) h
      exact identify e dis x y (Prod.ext m n)
    intro z
    obtain ⟨p,t,h,rfl⟩ := a.full z
    obtain ⟨y,rfl⟩ := e.surjective p
    rcases h with h|rfl
    · obtain ⟨i,hi⟩ := (rim y).mp h
      exact ⟨collar s i ⟨y,hi⟩ t,rfl⟩
    exact ⟨base s y,rfl⟩
  refine ⟨(Equiv.ofBijective _ bf).toHomeomorphOfContinuousClosed cf cf.isClosedMap,?_,
    fun _ p => a.last (e p)⟩
  intro z
  have test (p t) : a.slide (e p) t ∈ K ↔ p ∈ L := (a.ink _ _).trans (mark _)
  constructor
  · induction z using Quot.inductionOn with | _ z =>
    rcases z with y|⟨i,p,t⟩
    · exact fun h => .inl ⟨y,(test y 0).mp h,rfl⟩
    exact fun h => .inr (mem_iUnion.mpr ⟨i,(p,t),(test p t).mp h,rfl⟩)
  rintro (⟨y,hy,rfl⟩|h)
  · exact (test y 0).mpr hy
  obtain ⟨i,⟨p,t⟩,hp,rfl⟩ := mem_iUnion.mp h
  exact (test p t).mpr hp

#print axioms absorb

end Recess
end Diao
end
