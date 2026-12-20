module

public import Diao.Shelter

/-! Finite lists of germs on the two sides of the cut. A split has
its own location even when one or both lists are empty. -/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao
open Diagram (Grid)
open Surgery (Sphere)

structure Signals (q : ℕ) (J : Type) where
  mid : Fin q ⊕ J ↪ ℝ
  inner : ∀ i, mid i ∈ Ioo (0:ℝ) 1
  rate : (Fin q ⊕ J) → Bool → Set ℝ
  fin : ∀ i b, (rate i b).Finite
  ordinary : ∀ i, ∃ v, ∀ b, rate (.inl i) b = {v}

namespace Signals
variable {J : Type} {q : ℕ} (P : Signals q J)

def hits (b : Bool) (x y : ℝ) := ∃ i, ∃ v ∈ P.rate i b, y = P.mid i + v*x

structure Local (P : Signals q J) (f : Grid → Sphere) (U : Set Sphere) : Prop where
  cont : Continuous f
  cl : IsClosed U
  at_zero : ∀ y ∈ Icc (0:ℝ) 1, f (0,y) ∈ U → y ∈ range P.mid
  graph : ∀ i, ∀ᶠ z in 𝓝 ((0,P.mid i) : Grid), ∀ b, 0 ≤ signed b z.1 →
    (∀ j, z ≠ (0,P.mid (.inr j))) → (f z ∈ U ↔ ∃ v ∈ P.rate i b, z.2 = P.mid i + v*z.1)

variable {P} [Finite J] {f : Grid → Sphere} {U : Set Sphere}

theorem Local.strip (h : P.Local f U) : ∀ᶠ x in 𝓝 (0:ℝ), ∀ y ∈ Icc (0:ℝ) 1,
    ∀ b, 0 ≤ signed b x → (∀ j, (x,y) ≠ (0,P.mid (.inr j))) →
    (f (x,y) ∈ U ↔ P.hits b x y) := by
  have a : ∀ᶠ x in 𝓝 (0:ℝ), ∀ y ∈ Icc (0:ℝ) 1, ∀ b, 0 ≤ signed b x →
      (∀ j, (x,y) ≠ (0,P.mid (.inr j))) → f (x,y) ∈ U → P.hits b x y := by
    refine Plot.uniform isCompact_Icc fun y hy => ?_
    by_cases m : f (0,y) ∈ U
    · obtain ⟨i,rfl⟩ := h.at_zero y hy m
      filter_upwards [h.graph i] with z g b pos off v
      exact ⟨i,(g b pos off).mp v⟩
    filter_upwards [h.cont.continuousAt.eventually (h.cl.isOpen_compl.eventually_mem m)] with z n _ _ _ w
    exact (n w).elim
  have c : ∀ᶠ x in 𝓝 (0:ℝ), ∀ b i, ∀ v ∈ P.rate i b,
      0 ≤ signed b x → (∀ j, (x,P.mid i+v*x) ≠ (0,P.mid (.inr j))) → f (x,P.mid i+v*x) ∈ U := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun i => (P.fin i b).eventually_all.mpr fun v hv => ?_
    have t : Tendsto (fun x : ℝ => (x,P.mid i+v*x)) (𝓝 0) (𝓝 (0,P.mid i)) := by
      simpa using (show Continuous (fun x : ℝ => (x,P.mid i+v*x)) by fun_prop).tendsto 0
    filter_upwards [t.eventually (h.graph i)] with x g pos off
    exact (g b pos off).mpr ⟨v,hv,rfl⟩
  filter_upwards [a,c] with x u v y hy b pos off
  exact ⟨u y hy b pos off,by rintro ⟨i,w,m,rfl⟩; exact v b i w m pos off⟩

end Signals

namespace Material.Caps.Route

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p} {q : ℕ} (R : C.Route q)

abbrev Fork := {j // C.pole j ∈ R.T.J}
abbrev Whole := {j // C.pole j ∉ R.T.J}

def seat (j : R.Fork) := (R.split j j.property).choose
lemma middle (j) : R.seat j ∈ Ioo (0:ℝ) 1 := (R.split j j.property).choose_spec.1
lemma anchor (j) : R.E.line (0,R.seat j) = C.pole j := (R.split j j.property).choose_spec.2

def coord : Fin q ⊕ R.Fork → ℝ := Sum.elim R.rise R.seat

lemma coord_inj : Injective R.coord := by
  have ne (i j) : R.rise i ≠ R.seat j := fun e => (R.hit i).2.1 ⟨_,e.symm ▸ (R.anchor j).symm⟩
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (R.rise.injective e)
  · exact (ne i j e).elim
  · exact (ne j i e.symm).elim
  have k : R.seat i = R.seat j := e
  exact congrArg Sum.inr (Subtype.ext (C.pole_inj ((R.anchor i).symm.trans (k.symm ▸ R.anchor j))))

def arms (j : R.Fork) (b : Bool) := {i | post p i = j.val ∧ R.pass i = b}

lemma velocity (j : R.Fork) : ∃ v : Fin p.size.ends → ℝ,
    (∀ᶠ z in 𝓝 ((0,R.seat j) : Grid), ∀ i, post p i = j.val →
      (R.E.line z ∈ C.spoke i ↔ 0 < signed (R.pass i) z.1 ∧ z.2 = R.seat j+v i*z.1)) ∧
    ∀ b, InjOn v (R.arms j b) := by
  have a (i) : ∃ v : ℝ, ∀ᶠ z in 𝓝 ((0,R.seat j) : Grid), post p i = j.val →
      (R.E.line z ∈ C.spoke i ↔ 0 < signed (R.pass i) z.1 ∧ z.2 = R.seat j+v*z.1) := by
    by_cases m : post p i = j.val
    · obtain ⟨v,k⟩ := R.arm i _ (R.middle j) (m.symm ▸ R.anchor j)
      exact ⟨v,k.mono fun _ h _ => h⟩
    exact ⟨0,Eventually.of_forall fun _ n => (m n).elim⟩
  choose v h using a
  refine ⟨v,eventually_all.mpr h,?_⟩
  rintro b i ⟨hi,rfl⟩ k ⟨hk,hk'⟩ e
  let w (x : ℝ) : Grid := (signed (R.pass i) x,R.seat j+v i*signed (R.pass i) x)
  have l : Tendsto w (𝓝[>] 0) (𝓝 (0,R.seat j)) := by
    have c : Continuous w := by unfold w signed; split <;> fun_prop
    simpa [w,signed] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨x,hx,u,t⟩ := (eventually_mem_nhdsWithin.and (l.eventually ((h i).and (h k)))).exists
  have pos : 0 < signed (R.pass i) (w x).1 := by
    change 0 < signed _ (signed _ _); rw [signed_twice]; exact hx
  obtain ⟨⟨s,es⟩,no⟩ := (u hi).mpr ⟨pos,rfl⟩
  obtain ⟨⟨r,er⟩,_⟩ := (t hk).mpr ⟨hk'.symm ▸ pos,by rw [← e]⟩
  exact C.distinct (es.trans er.symm) (by intro z; rw [z,C.zero] at es; exact no (.inl es.symm))

def velocityAt (j : R.Fork) := (R.velocity j).choose

def data : Signals q R.Fork where
  mid := ⟨R.coord,R.coord_inj⟩
  inner := by rintro (i|j); exact (R.hit i).1; exact R.middle j
  rate := Sum.elim (fun i _ => {((R.hit i).2.2).choose}) (fun j b => R.velocityAt j '' R.arms j b)
  fin := by
    rintro (i|j) b
    · exact finite_singleton _
    exact (toFinite (R.arms j b)).image _
  ordinary i := ⟨_,fun _ => rfl⟩

lemma fork_count (j : R.Fork) (b) : (R.data.rate (.inr j) b).ncard = (R.arms j b).ncard :=
  ((R.velocity j).choose_spec.2 b).ncard_image

lemma seat_unique {y} (m : y ∈ Icc (0:ℝ) 1) (j : R.Fork) (e : R.E.line (0,y) = C.pole j) :
    R.seat j = y := by
  have k : (R.seat j : Plot.Phase) = y := congrArg Prod.snd
    (R.E.emb.injective ((R.anchor j).trans e.symm))
  have n : (R.seat j : Plot.Phase) ≠ 0 := Paint.Circular.nonzero (R.middle j)
  refine Paint.Circular.inj (Ioo_subset_Ico_self (R.middle j)) ⟨m.1,m.2.lt_of_ne ?_⟩ k
  rintro rfl; exact n (k.trans (AddCircle.coe_period _))

theorem local_data : R.data.Local R.E.line C.shadow := by
  refine ⟨R.E.cont,C.closed_shadow,?_,?_⟩
  · intro y m h
    by_cases v : R.E.line (0,y) ∈ range C.pole
    · obtain ⟨j,e⟩ := v
      let l : R.Fork := ⟨j,e.symm ▸ (R.E.at_wall _).mpr rfl⟩
      exact ⟨.inr l,R.seat_unique m l e.symm⟩
    obtain ⟨i,k⟩ := R.full y m v h
    exact ⟨.inl i,k⟩
  rintro (i|j)
  · filter_upwards [(R.hit i).2.2.choose_spec] with z h b _ _
    simpa [data,coord] using h
  have v := (R.velocity j).choose_spec.1
  have l := R.E.cont.tendsto (0,R.seat j)
  rw [R.anchor] at l
  have u := l.eventually (C.near_pole j)
  filter_upwards [u,v,continuous_snd.continuousAt.eventually
    (isOpen_Ioo.eventually_mem (R.middle j))] with z h d m b pos ne
  rw [h (fun k => ne j (R.E.line_inj m (R.middle j) (k.trans (R.anchor j).symm)))]
  change _ ↔ ∃ s ∈ R.velocityAt j '' R.arms j b, z.2 = R.seat j+s*z.1
  constructor
  · rintro ⟨i,e,l⟩
    obtain ⟨k,a⟩ := (d i e).mp l
    have eq : R.pass i = b := by
      cases c : R.pass i <;> cases b <;> simp [c,signed] at k pos ⊢ <;> linarith
    exact ⟨_,⟨i,⟨e,eq⟩,rfl⟩,a⟩
  rintro ⟨_,⟨i,⟨e,rfl⟩,rfl⟩,a⟩
  refine ⟨i,e,(d i e).mpr ⟨pos.lt_of_ne ?_,a⟩⟩
  intro eq
  have zero : z.1 = 0 := by cases c : R.pass i <;> simpa [c,signed,eq_comm] using eq
  rw [zero,mul_zero,add_zero] at a
  exact ne j (Prod.ext zero a)

#print axioms local_data

end Material.Caps.Route
end Diao
end
