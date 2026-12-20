module

public import Diao.Readback

/-!
Split just the top flange into two halves, in the abstract model, before
assigning it any spatial positions. The two input faces are unchanged.
-/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao.Flanges

open Rack

variable {X : Type} (s : Gate → Set X)

def anchor : Surface s → X := Quot.lift (Sum.elim id (fun z => z.2.1.val)) (by
  rintro _ _ ⟨_,_⟩; rfl)

def clock : Surface s → ℝ := Quot.lift
  (Sum.elim (fun _ => 0) (fun z => if z.1 = none then z.2.2.val else 0)) (by
    rintro _ _ ⟨g,p⟩; cases g <;> rfl)

theorem extended (K : Set X) (x : Surface s) : x ∈ extend s K ↔ anchor s x ∈ K := by
  constructor
  · rintro (⟨y,hy,rfl⟩|h)
    · exact hy
    obtain ⟨i,⟨p,t⟩,hp,rfl⟩ := mem_iUnion.mp h; exact hp
  induction x using Quot.inductionOn with | _ x =>
  rcases x with y|⟨i,p,t⟩
  · exact fun h => .inl ⟨y,h,rfl⟩
  exact fun h => .inr (mem_iUnion.mpr ⟨i,(p,t),h,rfl⟩)

def changeTime (t : unitInterval → unitInterval) (ht : t 0 = 0) : Surface s → Surface s :=
  Quot.lift (Sum.elim (base s) (fun z => collar s z.1 z.2.1 (if z.1 = none then t z.2.2 else z.2.2)))
    (by rintro _ _ ⟨g,p⟩; simp [ht,zero])

def first (t : unitInterval) : unitInterval :=
  ⟨t/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

def last (t : unitInterval) : unitInterval :=
  ⟨(1+(t:ℝ))/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

lemma first0 : first 0 = 0 := Subtype.ext (zero_div _)
lemma last1 : last 1 = 1 := Subtype.ext (by change (1+(1:ℝ))/2 = 1; norm_num)

def lower := Prod.map (changeTime s first first0) (id : Depth → Depth)

abbrev Tail := (s none × unitInterval) × Depth

def upper (x : Tail s) := (collar s none x.1.1 (last x.1.2),x.2)

theorem lower_inj : Injective (lower s) := by
  let t : unitInterval → unitInterval := fun x => ⟨min 1 (2*(x:ℝ)),
    le_min zero_le_one (by linarith [x.property.1]),min_le_left _ _⟩
  have t₀ : t 0 = 0 := Subtype.ext (by change min 1 (2*(0:ℝ)) = 0; norm_num)
  have inv : LeftInverse (changeTime s t t₀) (changeTime s first first0) := by
    intro x
    induction x using Quot.inductionOn with | _ x =>
    rcases x with y|⟨(_|i),p,r⟩
    · rfl
    · have h : t (first r) = r := Subtype.ext (by
        change min 1 (2*((r:ℝ)/2)) = r; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
        exact min_eq_right r.property.2)
      exact congrArg (collar s none p) h
    rfl
  exact inv.injective.prodMap injective_id

theorem upper_inj : Injective (upper s) := by
  rintro ⟨⟨x,t⟩,u⟩ ⟨⟨y,r⟩,v⟩ h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  have eq : (1+(t:ℝ))/2 = (1+(r:ℝ))/2 := congrArg (clock s) e
  exact Prod.ext (Prod.ext (Subtype.ext (congrArg (anchor s) e)) (Subtype.ext (by linarith))) f

theorem lower_clock (x) : clock s (lower s x).1 ≤ 1/2 := by
  rcases x with ⟨x,u⟩
  induction x using Quot.inductionOn with | _ x =>
  rcases x with y|⟨(_|i),p,t⟩
  · exact show (0:ℝ) ≤ 1/2 by norm_num
  · exact div_le_div_of_nonneg_right t.property.2 (by norm_num : (0:ℝ) ≤ 2)
  exact show (0:ℝ) ≤ 1/2 by norm_num

theorem touch (x) (y : Tail s) : lower s x = upper s y ↔
    y.1.2 = 0 ∧ x = (collar s none y.1.1 1,y.2) := by
  rcases y with ⟨⟨p,t⟩,v⟩
  have same : lower s (collar s none p 1,v) = upper s ((p,0),v) := by
    have eq : first 1 = last 0 := Subtype.ext (by change (1:ℝ)/2 = (1+0)/2; norm_num)
    exact Prod.ext (congrArg (collar s none p) eq) rfl
  constructor
  · intro h
    have le := lower_clock s x
    rw [h] at le
    change (1+(t:ℝ))/2 ≤ 1/2 at le
    have z : t = 0 := Subtype.ext (show (t:ℝ) = 0 by linarith [t.property.1])
    subst t; exact ⟨rfl,lower_inj s (h.trans same.symm)⟩
  rintro ⟨a,rfl⟩; change t = 0 at a; subst t; exact same

theorem both : range (lower s) ∪ range (upper s) = univ := by
  apply eq_univ_of_forall
  rintro ⟨x,u⟩
  induction x using Quot.inductionOn with | _ x =>
  rcases x with y|⟨(_|i),p,t⟩
  · exact .inl ⟨(base s y,u),rfl⟩
  · rcases le_total (t:ℝ) (1/2) with h|h
    · let z : unitInterval := ⟨2*(t:ℝ),by constructor <;> linarith [t.property.1]⟩
      have e : first z = t := Subtype.ext (by change 2*(t:ℝ)/2 = t; ring)
      exact .inl ⟨(collar s none p z,u),Prod.ext (congrArg (collar s none p) e) rfl⟩
    let z : unitInterval := ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩
    have e : last z = t := Subtype.ext (by change (1+(2*(t:ℝ)-1))/2 = t; ring)
    exact .inr ⟨((p,z),u),Prod.ext (congrArg (collar s none p) e) rfl⟩
  exact .inl ⟨(collar s (some i) p t,u),rfl⟩

variable [TopologicalSpace X]

theorem cont_collar (i) : Continuous (uncurry (collar s i)) :=
  continuous_quot_mk.comp (continuous_inr.comp
    (continuous_sigmaMk (σ := fun j => s j × unitInterval) (i := i)))

theorem cont_lower : Continuous (lower s) := by
  refine Continuous.prodMap ?_ continuous_id
  apply continuous_quot_lift
  refine (continuous_quot_mk.comp continuous_inl).sumElim (continuous_sigma_iff.mpr ?_)
  intro g
  cases g with
  | none => exact (cont_collar s none).comp (continuous_fst.prodMk
      ((continuous_snd.subtypeVal.div_const 2).subtype_mk _))
  | some i => exact cont_collar s (some i)

theorem cont_upper : Continuous (upper s) :=
  ((cont_collar s none).comp (continuous_fst.fst.prodMk
    (((continuous_const.add continuous_fst.snd.subtypeVal).div_const 2).subtype_mk _))).prodMk continuous_snd

#print axioms touch
#print axioms both
#print axioms cont_lower
#print axioms cont_upper

end Diao.Flanges
end
