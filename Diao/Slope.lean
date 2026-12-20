module

public import Diao.Tent

/-! Simultaneous one-sided straightening. Each operation preserves
the entire wall, the opposite side, and a neighborhood of each other
vertex. No regularity of either the Jordan curve or the arcs is used. -/

@[expose] public section

open Set Function Topology Filter

noncomputable section
namespace Diao.Plot.Equator
open Surgery (Sphere)
open Diagram (Grid)
open Paint.Wedge

variable {A : Seam} (B : Equator A) {I : Type} (S : Strings I)

lemma line_inj {p q : Grid} (hp : p.2 ∈ Ioo (0:ℝ) 1) (hq : q.2 ∈ Ioo (0:ℝ) 1)
    (e : B.line p = B.line q) : p = q := by
  refine wrap_inj (a := 0) ?_ ?_ (B.emb.injective e) <;> rw [zero_add]
  · exact Ioo_subset_Ico_self hp
  exact Ioo_subset_Ico_self hq

lemma depth (p b) : B.line p ∈ A.side b ↔ 0 < signed b p.1 := B.side _ b

lemma sign_cont (b : Bool) : Continuous (signed b) := by unfold signed; cases b <;> simp <;> fun_prop

def Straight (x : Sphere) (b : Bool) := ∀ y ∈ Ioo (0:ℝ) 1, B.line (0,y) = x →
  ∀ u ∈ S.entrants x (A.side b), ∃ v : ℝ, ∀ᶠ q in 𝓝 ((0,y) : Grid),
    B.line q ∈ S.middle u.2 ↔ 0 < signed b q.1 ∧ q.2 = y + v*signed b q.1

lemma change_side (b : Bool) {H : Sphere ≃ₜ Sphere} (fix : EqOn H id (A.side b)ᶜ) :
    ∃ C : Equator A, C.line = H ∘ B.line ∧ ∀ y, C.line (0,y) = B.line (0,y) := by
  have k (y) : H (B.f (0,y)) = B.f (0,y) :=
    fix (fun m => (A.reg b).off m (B.wall.subset (mem_range_self _)))
  have h (q : Cylinder) (a) : H (B.f q) ∈ A.side a ↔ 0 < signed a q.1 := by
    rw [← B.side]
    by_cases m : B.f q ∈ A.side b
    · have n : H (B.f q) ∈ A.side b := by_contra fun z => z ((H.injective (fix z)).symm ▸ m)
      cases b <;> cases a <;>
        first | exact iff_of_true n m | exact iff_of_false (A.opposite n) (A.opposite m)
    rw [fix m,id]
  exact ⟨⟨H ∘ B.f,H.isOpenEmbedding.comp B.emb,by simpa only [comp_apply,k] using B.wall,h⟩,
    rfl,fun _ => k _⟩

variable [Finite I]

lemma next (b : Bool) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    ∃ C : Equator A, (∀ a, C.line (0,a) = B.line (0,a)) ∧ C.Straight S (B.line (0,y)) b ∧
      ∀ z ∈ S.X, ∀ d, (z,d) ≠ (B.line (0,y),b) → B.Straight S z d → C.Straight S z d := by
  obtain ⟨r,hr,place,c,form,sub⟩ := B.shade b y S.fin hy
  obtain ⟨s,H,_,spread,fix,ray_in,full⟩ := c.straighten S
  have stay : EqOn H id (A.side b)ᶜ := fix.mono (compl_subset_compl.mpr sub)
  obtain ⟨C,hC,k⟩ := B.change_side b stay
  refine ⟨C,k,?_,?_⟩
  · intro v hv eq u hu
    have vy : v = y := (Prod.mk.inj (B.line_inj hv hy ((k v).symm.trans eq))).2
    subst v
    let w : S.entrants (B.line (0,y)) (A.side b) := ⟨u,hu⟩
    let a := r*(1-|s w|)
    let l := r*s w
    have pos : 0 < a := mul_pos hr (sub_pos.mpr (abs_lt.mpr (spread w)))
    have e (t : unitInterval) : H (c.f (ray (s w) t)) =
        C.line (signed b (a*t.val),y+l*t.val) := by
      rw [form,hC,comp_apply,comp_apply,tent_ray]
    have vmem (t : unitInterval) : y+l*t.val ∈ Ioo (0:ℝ) 1 := by
      have d := place _ (on_ray (Ioo_subset_Icc_self (spread w)) t.property)
      rw [tent_ray] at d; exact d
    have ev : ∀ᶠ q in 𝓝 ((0,y) : Grid), signed b q.1 < a :=
      ((sign_cont b).comp continuous_fst).continuousAt.eventually
        (eventually_lt_nhds (by cases b <;> simpa [signed] using pos))
    refine ⟨l/a,?_⟩
    filter_upwards [C.cont.continuousAt.eventually (by rw [k]; exact full),ev,
      continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hy)] with q all small m
    constructor
    · intro hit
      obtain ⟨t,h⟩ := all w hit
      rw [e] at h
      obtain rfl := C.line_inj (vmem t) m h
      refine ⟨(C.depth _ _).mp (hu.2 hit),?_⟩
      dsimp only
      rw [sign_sign,← mul_assoc,div_mul_cancel₀ _ pos.ne']
    rintro ⟨big,d⟩
    let t : unitInterval := ⟨signed b q.1/a,div_nonneg big.le pos.le,(div_le_one pos).mpr small.le⟩
    have h := ray_in w t (fun h => (div_pos big pos).ne' (congrArg Subtype.val h))
    rw [e] at h
    have kq : (signed b (a*t.val),y+l*t.val) = q := by
      apply Prod.ext
      · dsimp only [t]; rw [mul_div_cancel₀ _ pos.ne',sign_sign]
      dsimp only [t]; rw [d,mul_div_assoc',div_mul_eq_mul_div]
    exact kq ▸ h
  intro z hz d ne old x hx hz' u hu
  have here : B.line (0,x) = z := (k x).symm.trans hz'
  obtain ⟨l,h⟩ := old x hx here u hu
  refine ⟨l,?_⟩
  by_cases w : z = B.line (0,y)
  · have opp : d = !b := by cases b <;> cases d <;> first | rfl | exact (ne (Prod.ext w rfl)).elim
    filter_upwards [h] with q p
    by_cases hit : 0 < signed d q.1
    · have off : B.line q ∉ A.side b := fun t => A.opposite t (opp ▸ (B.depth _ d).mpr hit)
      rwa [hC,comp_apply,stay off,id]
    exact iff_of_false (fun l => hit ((C.depth q _).mp (hu.2 l))) (fun l => hit l.1)
  have outside := ((compact lt).image_of_continuousOn c.cont).isClosed.isOpen_compl.mem_nhds
    (c.empty z hz w)
  filter_upwards [h,B.cont.continuousAt.eventually (here.symm ▸ outside)] with q p n
  rwa [hC,comp_apply,fix (fun m => n (interior_subset m)),id]

theorem adapt (A : Seam) (S : Strings I) : ∃ B : Equator A, B.line 0 ∉ S.X ∧
    ∀ x ∈ S.X ∩ A.J, ∀ b, B.Straight S x b := by
  let R := (S.X ∩ A.J) ×ˢ (univ : Set Bool)
  suffices ∃ B : Equator A, B.line 0 ∉ S.X ∧ ∀ p ∈ R, B.Straight S p.1 p.2 by
    obtain ⟨C,free,s⟩ := this
    exact ⟨C,free,fun x h b => s (x,b) ⟨h,trivial⟩⟩
  have fin : R.Finite := (S.fin.inter_of_left _).prod finite_univ
  suffices ∀ T : Set (Sphere × Bool), T.Finite → T ⊆ R →
      ∃ B : Equator A, B.line 0 ∉ S.X ∧ ∀ p ∈ T, B.Straight S p.1 p.2 from this R fin Subset.rfl
  intro T f
  induction T,f using Set.Finite.induction_on with
  | empty =>
    obtain ⟨B⟩ := exists_for A
    obtain ⟨C,free⟩ := B.roll S.X S.fin
    exact fun _ => ⟨C,free,by simp⟩
  | @insert p T n _ ih =>
    obtain ⟨z,b⟩ := p
    intro sub
    obtain ⟨incl,sub⟩ := insert_subset_iff.mp sub
    obtain ⟨C,free,s⟩ := ih sub
    obtain ⟨y,hy,eq⟩ := C.representative (fun e => free (e.symm ▸ incl.1.1)) incl.1.2
    obtain ⟨K,old,h,l⟩ := C.next S b hy
    rw [eq] at h l
    refine ⟨K,fun m => free ((old 0) ▸ (show K.line (0,0) ∈ _ from m)),?_⟩
    rintro p (rfl|m)
    · exact h
    exact l _ (sub m).1.1 _ (by rintro e; exact n (e ▸ m)) (s p m)

#print axioms adapt

end Diao.Plot.Equator
end
