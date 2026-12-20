module

public import Diao.Exchange
import Mathlib.Analysis.Normed.Module.Connected

/-! A two-valued test for a local homeomorphism of the plane into the
projection sphere. Delete the discrete fibre of one point to work in
one plane throughout. The remaining parameter set stays connected. -/

@[expose] public section

open Set Function Topology Metric Filter

noncomputable section
namespace Diao.Bearing
open Diagram (Grid)
open Surgery (Sphere)

def pole : Sphere := Classical.choice (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
def read := invFun (Paint.sky pole).choose

structure Map (f : Grid → Sphere) : Prop where
  cont : Continuous f
  op : IsOpenMap f
  inj : IsLocallyInjective f

variable {S U : Set Grid} {p q : Grid} {u v : Time → Grid} {f : Grid → Sphere}

lemma Map.patch (m : Map f) (off : f p ≠ pole) (n : U ∈ 𝓝 p) :
    ∃ S, IsOpen S ∧ p ∈ S ∧ S ⊆ U ∧ InjOn f S ∧ Patch (read ∘ f) S := by
  obtain ⟨e,r⟩ := (Paint.sky pole).choose_spec
  let w := (Paint.sky pole).choose
  obtain ⟨V,o,h,i⟩ := m.inj p
  have k : range w ∈ 𝓝 (f p) := by rw [show range w = _ from r]; exact isOpen_compl_singleton.mem_nhds off
  obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem n
    (inter_mem (o.mem_nhds h) (m.cont.continuousAt.preimage_mem_nhds k)))
  have j := i.mono ((sub.trans inter_subset_right).trans inter_subset_left)
  have eq : EqOn (w ∘ (read ∘ f)) f (ball p a) := fun _ l => invFun_eq (sub l).2.2
  exact ⟨_,isOpen_ball,mem_ball_self ha,sub.trans inter_subset_left,j,convex_ball _ _,
    e.isEmbedding.continuousOn_iff.mpr (m.cont.continuousOn.congr eq),fun x hx y hy l =>
      j hx hy ((eq hx).symm.trans ((congrArg w l).trans (eq hy)))⟩

def arc (p : Grid) (r : ℝ) (t : Time) : Grid :=
  (p.1 + r * (t.val*(1-t.val)),p.2 + r * (2*t.val-1))

lemma tiny (n : S ∈ 𝓝 p) : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t, arc p r t ∈ S := by
  have c : Continuous (fun z : ℝ × Time => arc p z.1 z.2) := by unfold arc; fun_prop
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0:ℝ))
    (P := fun r t => arc p r t ∈ S) (fun t _ => c.continuousAt.preimage_mem_nhds (by simpa [arc]))
  exact h.mono fun _ k t => k t trivial

lemma starts (p : Grid) (r : ℝ) : arc p r 0 = (p.1,p.2-r) := by simp [arc,sub_eq_add_neg]

lemma ends (p : Grid) (r : ℝ) : arc p r 1 = arc p (-r) 0 := by norm_num [arc]

lemma ahead (p : Grid) {r : ℝ} (h : 0 < r) (t : Time) (i : t ≠ 0) (j : t ≠ 1) :
    p.1 < (arc p r t).1 ∧ (arc p (-r) t).1 < p.1 := by
  have k : 0 < t.val * (1-t.val) := mul_pos (unitInterval.pos_iff_ne_zero.mpr i)
    (sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr j))
  exact ⟨lt_add_of_pos_right _ (mul_pos h k),add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (neg_neg_of_pos h) k)⟩

lemma short (n : S ∈ 𝓝 p) : ∀ᶠ r in 𝓝[>] (0:ℝ), Run S (arc p r) (arc p (-r)) := by
  have b : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t, arc p (-r) t ∈ S :=
    (show Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) by simpa using continuous_neg.tendsto (0:ℝ)).eventually (tiny n)
  filter_upwards [eventually_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds ((tiny n).and b)]
    with r (h : 0 < r) ⟨a,b⟩
  have c (s) : Continuous (arc p s) := by unfold arc; fun_prop
  exact ⟨⟨c _,c _,a,b,ends p r,by rw [ends,neg_neg]⟩,by rw [starts,starts]; dsimp; linarith,
    fun t i j => (ahead p h t i j).2.trans (ahead p h t i j).1⟩

def Right (f : Grid → Sphere) (p : Grid) :=
  ∃ S ∈ 𝓝 p, Patch (read ∘ f) S ∧ ∃ u v, Run S u v ∧ Up (chord (read ∘ f) u v)

lemma Run.mono (w : Run S u v) (h : S ⊆ U) : Run U u v :=
  ⟨⟨w.left,w.right,fun t => h (w.inL t),fun t => h (w.inR t),w.endL,w.endR⟩,w.start,w.pass⟩

lemma judge (n : S ∈ 𝓝 p) (h : Patch (read ∘ f) S) (w : Run S u v) :
    Right f p ↔ Up (chord (read ∘ f) u v) := by
  refine ⟨?_,fun e => ⟨S,n,h,u,v,w,e⟩⟩
  rintro ⟨T,m,k,a,b,z,e⟩
  obtain ⟨_,l⟩ := (short (inter_mem n m)).exists
  exact (h.test (l.mono inter_subset_left) w).mp ((k.test z (l.mono inter_subset_right)).mp e)

def Direct (f : Grid → Sphere) := ∀ p, f p ≠ pole → Right f p

lemma Map.fiber (m : Map f) : (f ⁻¹' {pole}).Countable := by
  let X := f ⁻¹' {pole}
  have d : IsDiscrete X := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy => ?_
    obtain ⟨V,o,k,i⟩ := m.inj y
    exact ⟨V,o,subset_antisymm (fun x hx => i hx.1 k ((show f x = pole from hx.2).trans
      (show f y = pole from hy).symm)) (singleton_subset_iff.mpr ⟨k,hy⟩)⟩
  exact (isClosed_singleton.preimage m.cont).isLindelof.countable_of_isDiscrete d

lemma Map.unique (m : Map f) (a : f p ≠ pole) (b : f q ≠ pole) : Right f p ↔ Right f q := by
  have connected := m.fiber.isConnected_compl_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by norm_num [Grid,Module.finrank_prod]))
  refine connected.2.induction₂ (fun x y => Right f x ↔ Right f y) ?_
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) a b
  intro x hx
  obtain ⟨S,o,i,_,_,h⟩ := m.patch (p := x) hx univ_mem
  obtain ⟨_,w⟩ := (short (o.mem_nhds i)).exists
  filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds i)] with y hy
  exact (judge (o.mem_nhds i) h w).trans (judge (o.mem_nhds hy) h w).symm

lemma Map.direct (m : Map f) (a : f p ≠ pole) : Direct f ↔ Right f p :=
  ⟨fun k => k p a,fun k _ b => (m.unique a b).mp k⟩

#print axioms Map.unique

end Diao.Bearing
end
