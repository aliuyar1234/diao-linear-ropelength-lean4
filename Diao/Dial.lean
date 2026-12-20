module

public import Diao.Sense
import TauCeti.Topology.Instances.AddCircle.Lift
import TauCeti.Topology.Order.IntermediateValue

/-!
Lift the circumference coordinates of the two mouths to the real line.
In particular a change between two readings of the same sense lifts to
an increasing map fixing every mark, including the last one before the
chosen starting gap. No marks are needed to determine the sign.
-/

@[expose] public section

open Function
open Set hiding center

noncomputable section
namespace Diao

open Rack
open Belt (period)

variable {n : ℕ} {T : ℝ} {b : Bool} {k : Fin (n+1)} {α β : Cuff n ≃ₜ Cuff n}

private lemma modulo {P x y : ℝ} : (x : AddCircle P) = y ↔ ∃ i : ℤ, x + i*P = y := by
  rw [eq_comm,← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  exact exists_congr fun i => by rw [zsmul_eq_mul,eq_sub_iff_add_eq,add_comm]

private lemma rep (x : ℝ) : ∃ y ∈ Ico 0 (period n), ∃ i : ℤ, x = y + i*period n := by
  let _ : Fact (0 < period n) := ⟨Belt.pos n⟩
  obtain ⟨y,hy,eq⟩ := AddCircle.eq_coe_Ico (x : Label n)
  obtain ⟨i,e⟩ := modulo.mp eq
  exact ⟨y,hy,i,e.symm⟩

theorem Dial.line (d : Dial n T) : ∃ F : ℝ ≃o ℝ,
    (∀ x ∈ Ico 0 (period n), F x = d.f x) ∧ ∀ x, F (x + period n) = F x + T := by
  have pos := Belt.pos n
  let _ : Fact (0 < period n) := ⟨pos⟩
  let a := T / period n
  let u (x : ℝ) := d.f x - a*x
  have endpt : u 0 = u (period n) := by
    simp [u,d.lap,a,div_mul_cancel₀ _ pos.ne']
  have c := AddCircle.liftIco_zero_continuous endpt
    ((d.cont.sub (continuous_const.mul continuous_id)).continuousOn)
  let F (x : ℝ) := AddCircle.liftIco (period n) 0 u x + a*x
  have cont : Continuous F := (c.comp (AddCircle.continuous_mk' _)).add
    (continuous_const.mul continuous_id)
  have lap (x) : F (x + period n) = F x + T := by
    unfold F
    rw [AddCircle.coe_add_period,mul_add,← add_assoc,show a*period n = T from
      div_mul_cancel₀ _ pos.ne']
  have orig (x) (hx : x ∈ Ico 0 (period n)) : F x = d.f x := by
    unfold F
    rw [AddCircle.liftIco_coe_apply (by simpa using hx)]
    exact sub_add_cancel _ _
  have inj : Injective F := by
    have low {x} (hx : x ∈ Ico 0 (period n)) : F x ∈ Ico (d.f 0) (d.f 0+T) := by
      rw [orig x hx,← d.lap]
      exact ⟨d.inc.monotoneOn (left_mem_Icc.mpr pos.le) (Ico_subset_Icc_self hx) hx.1,
        d.inc (Ico_subset_Icc_self hx) (right_mem_Icc.mpr pos.le) hx.2⟩
    intro x y eq
    obtain ⟨z,hz,i,rfl⟩ := rep (n := n) x
    obtain ⟨w,hw,j,rfl⟩ := rep (n := n) y
    rw [AddCircle.lift_add_int_mul lap,AddCircle.lift_add_int_mul lap] at eq
    have e : (F z : AddCircle T) = F w :=
      modulo.mpr ⟨i-j,by rw [Int.cast_sub,sub_mul]; linarith⟩
    let _ : Fact (0 < T) := ⟨d.pos⟩
    have same := AddCircle.injOn_coe_Ico T _ (low hz) (low hw) e
    obtain rfl : i = j := Int.cast_injective (α := ℝ)
      (mul_right_cancel₀ d.pos.ne' (add_left_cancel (same ▸ eq : F w + i*T = F w + j*T)))
    rw [orig _ hz,orig _ hw] at same
    rw [d.inc.injOn (Ico_subset_Icc_self hz) (Ico_subset_Icc_self hw) same]
  have inc := (cont.strictMono_of_inj inj).resolve_right (fun dec => by
    have e := dec (lt_add_of_pos_right (0:ℝ) pos)
    rw [lap] at e; exact (lt_add_of_pos_right _ d.pos).asymm e)
  exact ⟨inc.orderIsoOfSurjective _ (cont.surjective_of_forall_add_eq_add d.pos.ne' lap),orig,lap⟩

private lemma lift_sign (h : Sense b k α) : ∃ F : ℝ ≃o ℝ,
    (∀ x, F (x + period n) = F x + period n) ∧
    ∀ (x : ℝ) (u : Depth), α (x,u) = ((signed b (F x) : Label n),u) := by
  obtain ⟨T,l,r,eq⟩ := h.direction
  obtain ⟨L,ol,pl⟩ := l.line
  obtain ⟨R,or',pr⟩ := r.line
  have addR (y : ℝ) (i : ℤ) : R.symm (y+i*T) = R.symm y + i*period n := by
    apply R.injective; rw [R.apply_symm_apply,AddCircle.lift_add_int_mul pr,R.apply_symm_apply]
  let f (x : ℝ) := R.symm (signed b (L x))
  have add (x : ℝ) (i : ℤ) : f (x+i*period n) = f x + signed b (i*period n) := by
    unfold f
    rw [AddCircle.lift_add_int_mul pl]
    cases b
    · simp only [signed,Bool.false_eq_true,ite_false,neg_add]
      simpa only [Int.cast_neg,neg_mul] using addR (-L x) (-i)
    exact addR _ i
  have maps (x : ℝ) (u : Depth) : α (x,u) = ((f x : Label n),u) := by
    obtain ⟨y,hy,i,rfl⟩ := rep (n := n) x
    have coe (z : ℝ) (i : ℤ) : ((z+i*period n : ℝ) : Label n) = z :=
      (modulo.mpr ⟨i,rfl⟩).symm
    have err : ((f (y+i*period n) : ℝ) : Label n) = f y := by
      rw [add]
      cases b
      · simp [signed]
      exact coe _ _
    rw [coe,err]
    obtain ⟨z,hz,j,e⟩ := rep (n := n) (f y)
    rw [e,coe]
    apply (eq y hy z hz u).mpr
    have a := congrArg R e
    unfold f at a
    rw [R.apply_symm_apply,ol _ hy,AddCircle.lift_add_int_mul pr,or' _ hz] at a
    exact ⟨-j,by rw [Int.cast_neg,neg_mul]; linarith⟩
  let G (x : ℝ) := signed b (f x)
  have bij : Surjective G := by
    intro y
    refine ⟨L.symm (signed b (R (signed b y))),?_⟩
    cases b <;> simp [G,f,signed]
  have inc : StrictMono G := by
    intro x y lt
    cases b <;> simpa [G,f,signed] using lt
  refine ⟨inc.orderIsoOfSurjective _ bij,?_,?_⟩
  · intro x
    change G _ = G _ + _
    have hi := add x 1
    cases b <;> simp [G,signed] at hi ⊢ <;> linarith
  intro x u
  change α _ = ((signed b (G x) : Label n),u)
  rw [maps]; cases b <;> simp [G,signed]

theorem Sense.relative (h : Sense b k α) (e : Sense b k β) : ∃ G : ℝ ≃o ℝ,
    (∀ x, G (x + period n) = G x + period n) ∧ (∀ i : Fin n, G i.val = i.val) ∧
    ∀ (x : ℝ) (u : Depth), β (G x,u) = α (x,u) := by
  obtain ⟨A,pa,ma⟩ := lift_sign h
  obtain ⟨B,pb,mb⟩ := lift_sign e
  let F := A.trans B.symm
  have lap (x) : F (x+period n) = F x + period n := by
    apply B.injective; simp [F,pa,pb]
  have act (x : ℝ) (u : Depth) : β (F x,u) = α (x,u) := by
    rw [ma,mb]; simp [F]
  by_cases hn : 0 < n
  · have move (i : Fin n) : (F i.val : Label n) = label i :=
      (Prod.mk.inj (β.injective ((act i.val center).trans ((h.names i).trans (e.names i).symm)))).1
    obtain ⟨j,hj⟩ := modulo.mp (move ⟨0,hn⟩)
    simp only [Nat.cast_zero] at hj
    let g := F.trans (OrderIso.addRight (j*period n))
    have fixed : g 0 = 0 := hj
    have step (x) : g (x+period n) = g x + period n := by simp [g,lap]; ring
    have eq (x : ℝ) : (g x : Label n) = F x := (modulo.mpr ⟨j,rfl⟩).symm
    refine ⟨g,step,?_,fun x u => by rw [eq,act]⟩
    intro i
    let _ : Fact (0 < period n) := ⟨Belt.pos _⟩
    have lo : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
    have hi : (i.val:ℝ) < period n := by exact_mod_cast i.isLt.trans_le (le_max_right 1 n)
    have last : g (period n) = period n := by simpa [fixed] using step 0
    refine AddCircle.injOn_coe_Ico (period n) 0 ?_ (by rw [zero_add]; exact ⟨lo,hi⟩)
      ((eq i.val).trans (move i))
    rw [zero_add]; exact ⟨fixed ▸ g.monotone lo,(g.strictMono hi).trans_eq last⟩
  exact ⟨F,lap,fun i => (hn ((Nat.zero_le i.val).trans_lt i.isLt)).elim,act⟩

theorem Sense.uniform (h : Sense b k α) (x : Label n) (u : Depth) :
    α (x,u) = ((α (x,center)).1,u) := by
  let _ : Fact (0 < period n) := ⟨Belt.pos n⟩
  obtain ⟨F,_,maps⟩ := lift_sign h
  obtain ⟨z,_,rfl⟩ := AddCircle.eq_coe_Ico x
  rw [maps,maps]

theorem Sense.slide (h : Sense b k α) (e : Sense b k β) :
    ∃ f : C(unitInterval × Label n,Label n),
      (∀ t, Bijective fun x => f (t,x)) ∧ (∀ x, f (0,x) = x) ∧
      (∀ x u, β (f (1,x),u) = α (x,u)) ∧ ∀ t i, f (t,label i) = label i := by
  have pos := Belt.pos n
  let _ : Fact (0 < period n) := ⟨pos⟩
  obtain ⟨G,lap,fixed,act⟩ := h.relative e
  have diff := AddCircle.periodic_sub_of_lift lap
  let u := AddCircle.liftIco (period n) 0 (fun x => G x - x)
  have uc : Continuous u := AddCircle.liftIco_zero_continuous
    (by simpa using (diff 0).symm) (G.continuous.sub continuous_id).continuousOn
  let f : C(unitInterval × Label n,Label n) :=
    ⟨fun p => p.2 + ((p.1.val * u p.2 : ℝ) : Label n),continuous_snd.add
      ((AddCircle.continuous_mk' _).comp (continuous_fst.subtypeVal.mul (uc.comp continuous_snd)))⟩
  have lifted (t : unitInterval) (x : ℝ) : f (t,x) = ((x+t.val*(G x-x) : ℝ) : Label n) := by
    dsimp only [f,u,ContinuousMap.coe_mk]
    rw [AddCircle.liftIco_coe_apply_of_periodic diff,AddCircle.coe_add]
  refine ⟨f,?_,fun x => by simp [f],?_,fun t i => by simp [label,lifted,fixed]⟩
  · intro t
    have inc : StrictMono (fun x => x+t.val*(G x-x)) := by
      intro x y lt
      dsimp only
      rcases t.property.2.lt_or_eq with less|eq
      · nlinarith only [mul_pos (sub_pos.mpr less) (sub_pos.mpr lt),
          mul_nonneg t.property.1 (sub_pos.mpr (G.strictMono lt)).le]
      simp [eq,lt]
    simpa only [AddCircle.coe_homeomorphOfLift] using
      (AddCircle.homeomorphOfLift (fun x => f (t,x)) pos.ne' inc.injective
      (continuous_id.add (continuous_const.mul (G.continuous.sub continuous_id)))
      (AddCircle.add_mul_sub_add_period lap t) (lifted t)).bijective
  intro x v
  obtain ⟨z,_,rfl⟩ := AddCircle.eq_coe_Ico x
  simpa only [lifted,Set.Icc.coe_one,one_mul,add_sub_cancel] using act z v

#print axioms Dial.line
#print axioms Sense.relative
#print axioms Sense.slide

end Diao
end
