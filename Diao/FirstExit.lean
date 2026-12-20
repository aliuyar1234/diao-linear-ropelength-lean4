module

public import Diao.FanMap
public import Diao.Slit

/-! Stop each incident arc at its first positive exit from a one-sided
neighborhood. Later returns can accumulate at the exit, but never at
the vertex. -/

@[expose] public section

open Set Function Topology Filter

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)
open Diagram (Grid)
open Paint.Wedge

variable {x y : Sphere} {T U L : Set Sphere}

lemma first_exit {p : Path x y} (c : IsClosed T) (no : y ∉ T)
    (start : ∀ᶠ t in 𝓝 (0:unitInterval), t ≠ 0 → p t ∈ interior T) :
    ∃ t ∈ Ioo (0:unitInterval) 1, p t ∈ frontier T ∧ MapsTo p (Ioo 0 t) (interior T) := by
  obtain ⟨d,pos,a⟩ := exists_Ico_subset_of_mem_nhds start ⟨1,zero_lt_one⟩
  let B := Ici d ∩ p ⁻¹' (interior T)ᶜ
  have cl : IsCompact B := (isClosed_Ici.inter
    (isOpen_interior.isClosed_compl.preimage p.continuous)).isCompact
  obtain ⟨t,⟨ht,n⟩,min⟩ := cl.exists_isMinOn ⟨1,show d ≤ 1 from le_top,fun h => no
    (p.target ▸ interior_subset (show p 1 ∈ interior T from h))⟩ continuousOn_id
  have h := pos.trans_le ht
  have sub : MapsTo p (Ioo 0 t) (interior T) := by
    intro u m
    rcases lt_or_ge u d with k|k
    · exact a ⟨m.1.le,k⟩ m.1.ne'
    exact by_contra fun j => m.2.not_ge (min ⟨k,j⟩)
  have b := image_closure_subset_closure_image (s := Ioo 0 t) p.continuous
  rw [closure_Ioo h.ne] at b
  have m := (b.trans (closure_minimal ((mapsTo_iff_image_subset.mp sub).trans interior_subset) c))
    (mem_image_of_mem _ (right_mem_Icc.mpr h.le))
  exact ⟨t,⟨h,lt_of_le_of_ne le_top (by rintro rfl; rw [p.target] at m; exact no m)⟩,
    ⟨subset_closure m,n⟩,sub⟩

lemma Edge.shorten (h : Edge x y L) (c : IsClosed T) (no : y ∉ T)
    (sub : L \ {x,y} ⊆ U) (near : ∀ᶠ z in 𝓝 x, z ∈ U → z ∈ interior T) :
    ∃ p : unitInterval → Sphere, Continuous p ∧ Injective p ∧ p 0 = x ∧ p 1 ∈ frontier T ∧
      (∀ t ≠ 0, p t ∈ L \ {x,y}) ∧ (∀ t ≠ 0, t ≠ 1 → p t ∈ interior T) ∧
      ∀ᶠ z in 𝓝 x, z ∈ L → z ∈ range p := by
  obtain ⟨a,_,i,_,_,rfl⟩ := h
  have core {t} (m : t ∈ Ioo (0:unitInterval) 1) : a t ∈ range a \ {x,y} :=
    (arc_interior a i).subset (mem_image_of_mem _ m)
  have ev : ∀ᶠ t in 𝓝 (0:unitInterval), a t ∈ U → a t ∈ interior T :=
    a.continuous.continuousAt.eventually (by rw [a.source]; exact near)
  obtain ⟨u,⟨l,r⟩,hit,inU⟩ := first_exit (p := a) c no (by
    filter_upwards [ev,eventually_lt_nhds zero_lt_one] with t e lt
    exact fun k => e (sub (core ⟨lt_of_le_of_ne bot_le (Ne.symm k),lt⟩)))
  let b (t : unitInterval) : unitInterval := ⟨t.val*u.val,mul_nonneg t.property.1 u.property.1,
    (mul_le_of_le_one_left u.property.1 t.property.2).trans u.property.2⟩
  have pos : 0 < u.val := l
  have mono : StrictMono b := fun _ _ k => mul_lt_mul_of_pos_right k pos
  have first : b 0 = 0 := Subtype.ext (zero_mul _)
  have last : b 1 = u := Subtype.ext (one_mul _)
  have le (t) : b t ≤ u := last ▸ mono.monotone (show t ≤ 1 from le_top)
  have post {t} (n : t ≠ 0) : 0 < b t := first ▸ mono (lt_of_le_of_ne bot_le (Ne.symm n))
  refine ⟨a ∘ b,a.continuous.comp (by unfold b; fun_prop),i.comp mono.injective,
    by rw [comp_apply,first,a.source],by rw [comp_apply,last]; exact hit,
    fun t n => core ⟨post n,(le _).trans_lt r⟩,fun t n m => inU ⟨post n,?_⟩,?_⟩
  · exact (mono (lt_of_le_of_ne le_top m)).trans_eq last
  have closed := (isClosed_Ici.isCompact.image a.continuous (s := Ici u)).isClosed
  have miss : x ∉ a '' Ici u := by
    rintro ⟨s,hs,e⟩; rw [i (e.trans a.source.symm)] at hs; exact l.not_ge hs
  filter_upwards [closed.isOpen_compl.mem_nhds miss] with z notMem
  rintro ⟨t,rfl⟩
  have lt : t.val < u.val := lt_of_not_ge fun n => notMem (mem_image_of_mem _ n)
  exact ⟨⟨t.val/u.val,div_nonneg t.property.1 pos.le,(div_le_one pos).mpr lt.le⟩,
    congrArg a (Subtype.ext (div_mul_cancel₀ _ pos.ne'))⟩

structure Corner (x : Sphere) (U : Set Sphere) (X : Set Sphere) where
  f : Grid → Sphere
  cont : ContinuousOn f M
  inj : InjOn f M
  zero : f 0 = x
  near : ∀ᶠ z in 𝓝 x, z ∈ U → z ∈ interior (f '' M)
  land : ∀ z ∈ frontier (f '' M), z ∈ U → ∃ s ∈ Ioo (-1:ℝ) 1, z = f (ray s 1)
  empty : ∀ y ∈ X, y ≠ x → y ∉ f '' M

namespace Strings
variable {I : Type} {S : Strings I}

def entrants (S : Strings I) (x : Sphere) (U : Set Sphere) :=
  {u ∈ S.atPoint x | S.middle u.2 ⊆ U}

theorem direct_end (u : S.entrants x U) :
    ∃ y ∈ S.X, y ≠ x ∧ Edge x y (S.L u.val.2) ∧ S.middle u.val.2 = S.L u.val.2 \ {x,y} := by
  obtain ⟨⟨b,i⟩,e,k⟩ := u
  change S.foot (b,i) = x at e
  subst x; cases b
  · exact ⟨_,S.stop i,(S.ne i).symm,S.arcs i,rfl⟩
  exact ⟨_,S.start i,S.ne i,(S.arcs i).rev,by simp [middle,foot,pair_comm (S.b i) (S.a i)]⟩

lemma entrant_unique {u v : S.entrants x U} {z : Sphere}
    (a : z ∈ S.middle u.val.2) (b : z ∈ S.middle v.val.2) : u = v := by
  have e := S.apart _ _ _ a.1 b.1 (S.off _ a)
  obtain ⟨⟨c,i⟩,p,_⟩ := u; obtain ⟨⟨d,j⟩,q,_⟩ := v
  change i = j at e; subst j
  have eq := (show S.foot (c,i) = x from p).trans (show S.foot (d,i) = x from q).symm
  apply Subtype.ext
  cases c <;> cases d <;> first | rfl | exact (S.ne i eq).elim | exact (S.ne i eq.symm).elim

end Strings

theorem Corner.straighten {I : Type} [Finite I] (S : Strings I)
    (c : Corner x U S.X) :
    ∃ (s : S.entrants x U → ℝ) (H : Sphere ≃ₜ Sphere), Injective s ∧
      (∀ u, s u ∈ Ioo (-1:ℝ) 1) ∧ EqOn H id (interior (c.f '' M))ᶜ ∧
      (∀ u (t : unitInterval), t ≠ 0 → H (c.f (ray (s u) t)) ∈ S.middle u.val.2) ∧
      ∀ᶠ z in 𝓝 x, ∀ u : S.entrants x U, z ∈ S.middle u.val.2 →
        ∃ t : unitInterval, H (c.f (ray (s u) t)) = z := by
  have one (u : S.entrants x U) : ∃ (p : unitInterval → Sphere) (s : ℝ), s ∈ Ioo (-1:ℝ) 1 ∧
      Continuous p ∧ Injective p ∧ p 0 = x ∧ p 1 = c.f (ray s 1) ∧
      (∀ t ≠ 0, p t ∈ S.middle u.val.2) ∧ (∀ t ≠ 0, t ≠ 1 → p t ∈ interior (c.f '' M)) ∧
      ∀ᶠ z in 𝓝 x, z ∈ S.middle u.val.2 → z ∈ range p := by
    obtain ⟨y,h,ne,a,b⟩ := S.direct_end u
    obtain ⟨p,cp,i,z,endp,sub,d,e⟩ := a.shorten ((compact lt).image_of_continuousOn c.cont).isClosed
      (c.empty _ h ne) (b ▸ u.property.2) c.near
    rw [← b] at sub
    obtain ⟨s,t,r⟩ := c.land _ endp (u.property.2 (sub 1 one_ne_zero))
    exact ⟨p,s,t,cp,i,z,r,sub,d,e.mono fun _ k l => k l.1⟩
  choose p s hs cp ip z stop sub d e using one
  have fan : Paint.Wedge.Fan c.f s p := by
    refine ⟨c.cont,c.inj,hs,cp,fun i => (z i).trans c.zero.symm,stop,d,?_⟩
    intro i j t u eq
    by_cases n : t = 0
    · subst t; exact ⟨ip j ((z j).trans ((z i).symm.trans eq)),fun h => (h rfl).elim⟩
    have off : u ≠ 0 := by rintro rfl; rw [z,← z i] at eq; exact n (ip _ eq)
    obtain rfl : i = j := Strings.entrant_unique (sub i t n) (eq.symm ▸ sub j u off)
    exact ⟨ip _ eq,fun _ => rfl⟩
  obtain ⟨H,fix,act⟩ := fan.straighten
  refine ⟨s,H,fun i j k => (fan.apart i j 1 1 (by rw [stop,stop,k])).2 one_ne_zero,
    hs,fix,fun i t h => (act i t).symm ▸ sub i t h,?_⟩
  filter_upwards [eventually_all.mpr e] with y hy u a
  obtain ⟨t,k⟩ := hy u a
  exact ⟨t,(act _ _).trans k⟩

#print axioms Edge.shorten
#print axioms Corner.straighten

end Diao.Plot
end
