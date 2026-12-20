module

public import Diao.Bearing

/-! Compare charts along an arc by the side of a closed set. The
parameter speeds on that arc need not agree. -/

@[expose] public section

open Set Function Topology Filter

noncomputable section
namespace Diao.Bearing
open Diagram (Grid)
open Surgery (Sphere)

variable {f g : Grid → Sphere} {x y : ℝ} {Y Z : ℝ → ℝ} {A : Set Sphere}

lemma Map.pull (b : Map g) {T} (o : IsOpen T) (k : T.Nonempty) (i : InjOn g T) :
    ∃ j : Sphere → Grid, ContinuousOn j (g '' T) ∧ (∀ q, j q ∈ T) ∧
    EqOn (g ∘ j) id (g '' T) ∧ EqOn (j ∘ g) id T := by
  let _ := k.to_subtype
  let G := T.domRestrict g
  have e : IsOpenEmbedding G := .of_continuous_injective_isOpenMap
    (b.cont.comp continuous_subtypeVal) i.injective (b.op.domRestrict o)
  have eq : EqOn (G ∘ invFun G) id (g '' T) := by
    rw [← range_domRestrict]
    exact fun _ h => invFun_eq h
  have c : ContinuousOn (invFun G) (g '' T) :=
    e.isEmbedding.continuousOn_iff.mpr (continuousOn_id.congr eq)
  exact ⟨Subtype.val ∘ invFun G,continuous_subtypeVal.comp_continuousOn c,fun _ => Subtype.property _,
    eq,fun p hp => congrArg Subtype.val (leftInverse_invFun i.injective ⟨p,hp⟩)⟩

def Side (f : Grid → Sphere) (A : Set Sphere) (x y : ℝ) :=
  ∀ᶠ p in 𝓝 ((x,y) : Grid), f p ∈ A ↔ p.1 ≤ x

private lemma contact (a : Map f) (b : Map g) (c : Continuous Y) (i : StrictMono Y) (l : StrictMono Z)
    {t} (d : ContinuousAt Z t) (off : f (x,Y t) ≠ pole)
    (eq : ∀ᶠ s in 𝓝 t, f (x,Y s) = g (y,Z s))
    (left : Side f A x (Y t)) (right : Side g A y (Z t)) : Direct f ↔ Direct g := by
  have z : g (y,Z t) ≠ pole := eq.self_of_nhds ▸ off
  obtain ⟨T,o,h,R,inj,H⟩ := b.patch z right
  obtain ⟨j,cj,into,act,ret⟩ := b.pull o ⟨_,h⟩ inj
  have inT := o.mem_nhds h
  have n : g '' T ∈ 𝓝 (f (x,Y t)) := eq.self_of_nhds.symm ▸ b.op.image_mem_nhds inT
  obtain ⟨S,u,k,B,_,F⟩ := a.patch off (inter_mem left (a.cont.continuousAt.preimage_mem_nhds n))
  have inS := u.mem_nhds k
  let L (p : Grid) := (p.1,Y p.2)
  let M := j ∘ f ∘ L
  have cl : Continuous L := continuous_fst.prodMk (c.comp continuous_snd)
  have zt : ∀ᶠ s in 𝓝 t, (y,Z s) ∈ T := (continuousAt_const (y := y)).prodMk_nhds d inT
  have edge : ∀ᶠ s in 𝓝 t, M (x,s) = (y,Z s) := by
    filter_upwards [eq,zt] with s e m
    exact (congrArg j e).trans (ret m)
  let W := L ⁻¹' S ∩ Prod.snd ⁻¹' {s | M (x,s) = (y,Z s)}
  have m : W ∈ 𝓝 ((x,t) : Grid) := inter_mem (cl.continuousAt.preimage_mem_nhds inS)
    (continuous_snd.continuousAt.preimage_mem_nhds edge)
  obtain ⟨r,w⟩ := (short m).exists
  have leftRun : Run S (L ∘ arc (x,t) r) (L ∘ arc (x,t) (-r)) :=
    ⟨⟨cl.comp w.left,cl.comp w.right,fun s => (w.inL s).1,fun s => (w.inR s).1,
      congrArg L w.endL,congrArg L w.endR⟩,i w.start,w.pass⟩
  have cut {p} (np : p ∈ W) : g (M p) = f (L p) := act (B np.1).2
  have sign {p} (np : p ∈ W) : (M p).1 ≤ y ↔ p.1 ≤ x :=
    (R (into _)).symm.trans ((iff_of_eq (congrArg (· ∈ A) (cut np))).trans (B np.1).1)
  have cm {v : Time → Grid} (cv : Continuous v) (iv : ∀ s, v s ∈ W) : Continuous (M ∘ v) :=
    cj.comp_continuous (a.cont.comp (cl.comp cv)) (fun s => (B (iv s).1).2)
  have start (s) (h : arc (x,t) s 0 ∈ W) : (M (arc (x,t) s 0)).2 = Z (arc (x,t) s 0).2 := by
    have e : M (x,(arc (x,t) s 0).2) = (y,Z (arc (x,t) s 0).2) := h.2
    rw [starts] at e ⊢; exact congrArg Prod.snd e
  have hr : 0 < r := by have m := w.start; rw [starts,starts] at m; dsimp at m; linarith
  have rightRun : Run T (M ∘ arc (x,t) r) (M ∘ arc (x,t) (-r)) := by
    refine ⟨⟨cm w.left w.inL,cm w.right w.inR,fun _ => into _,fun _ => into _,
      congrArg M w.endL,congrArg M w.endR⟩,?_,?_⟩
    · simp only [comp_apply,start _ (w.inL _),start _ (w.inR _)]; exact l w.start
    intro s e k
    have q := ahead (x,t) hr s e k
    exact ((sign (w.inR s)).mpr q.2.le).trans_lt (lt_of_not_ge fun bad => q.1.not_ge
      ((sign (w.inL s)).mp bad))
  rw [a.direct off,b.direct z,judge inS F leftRun,judge inT H rightRun]
  exact iff_of_eq (congrArg Up (funext fun s => (congrArg₂ (fun p q => read p-read q)
    (cut (w.inL s)) (cut (w.inR s))).symm))

theorem Map.parallel (a : Map f) (b : Map g) (c : Continuous Y) (i : StrictMono Y) (l : StrictMono Z)
    {s : ℝ} (meet : ∀ᶠ t in 𝓝 s, f (x,Y t) = g (y,Z t) ∧ Side f A x (Y t) ∧ Side g A y (Z t)) :
    Direct f ↔ Direct g := by
  have cnt := a.fiber.preimage (show Injective (fun t => (x,Y t)) from
    fun _ _ e => i.injective (Prod.mk.inj e).2)
  have dense := (cnt.union l.monotone.countable_not_continuousAt).dense_compl ℝ
  obtain ⟨S,h,o,k⟩ := mem_nhds_iff.mp meet
  obtain ⟨t,m,w⟩ := dense.exists_mem_open o ⟨s,k⟩
  exact contact a b c i l (by_contra fun n => m (.inr n)) (fun n => m (.inl n))
    ((eventually_mem_set.mpr (o.mem_nhds w)).mono fun _ ht => (h ht).1) (h w).2.1 (h w).2.2

#print axioms Map.parallel

end Diao.Bearing
end
