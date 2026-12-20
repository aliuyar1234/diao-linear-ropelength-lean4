module

public import Diao.Pipes
public import Diao.Transport

/-!
The folded-rim coordinates *in the transverse plane*. A quarter turn
acts by an isometry of the max norm. The level `u = 0` is the perimeter
of the square of half-side `S`; the chart also extends inward to give
room for a two-sided collar of a profile that reaches zero. No bound on
the slope of the profile is used in the inverse estimate.
-/

@[expose] public section

open Set Metric Function Topology

noncomputable section
namespace Diao.Square

def turn : (ℝ × ℝ) ≃ᵢ (ℝ × ℝ) where
  toFun p := (p.2,-p.1)
  invFun p := (-p.2,p.1)
  left_inv p := by simp
  right_inv p := by simp
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    change max (dist p.2 q.2) (dist (-p.1) (-q.1)) = max (dist p.1 q.1) (dist p.2 q.2)
    rw [dist_neg_neg,max_comm]

lemma turn_four : turn ^ (4:ℤ) = 1 := by
  rw [zpow_ofNat]
  ext p <;> simp [pow_succ,turn,IsometryEquiv.mul_apply]

private lemma periodic_pow (i k : ℤ) : turn ^ (i + 4*k) = turn ^ i := by
  rw [zpow_add,zpow_mul,turn_four,one_zpow,mul_one]

private lemma fix_zero (i : ℤ) : (turn ^ i) 0 = 0 := by
  have e := periodic_pow (i%4) (i/4)
  rw [Int.emod_add_mul_ediv] at e
  rw [e]
  have a := Int.emod_nonneg i (by decide : (4:ℤ) ≠ 0)
  have b := Int.emod_lt_of_pos i (by decide : (0:ℤ) < 4)
  generalize i % 4 = r at *
  interval_cases r <;> norm_num [pow_succ,IsometryEquiv.mul_apply,turn]

def ramp (S x u : ℝ) := max (u-(2*S-x)/4) 0 - max (u-x/4) 0

def along (S x u : ℝ) := x-S + ramp S x u - ramp S x (-u)

def side (S x u : ℝ) : ℝ × ℝ := (along S x u,S+u)

def place (S s u : ℝ) : ℝ × ℝ :=
  let i := ⌊s/(2*S)⌋
  (turn ^ i) (side S (s-i*(2*S)) u)

variable {S x y u v s t : ℝ}

private lemma coords (hs : 0 < S) (s u : ℝ) :
    ∃ (i : ℤ) (x : ℝ), x ∈ Ico 0 (2*S) ∧ s = x+i*(2*S) ∧
      place S s u = (turn ^ i) (side S x u) := by
  have pos : 0 < 2*S := by positivity
  refine ⟨⌊s/(2*S)⌋,s-⌊s/(2*S)⌋*(2*S),⟨sub_nonneg.mpr ((le_div_iff₀ pos).mp
    (Int.floor_le _)),?_⟩,(sub_add_cancel _ _).symm,rfl⟩
  linarith only [(div_lt_iff₀ pos).mp (Int.lt_floor_add_one (s/(2*S)))]

theorem place_turn (hs : 0 < S) (i : ℤ) (s u : ℝ) :
    place S (s+i*(2*S)) u = (turn ^ i) (place S s u) := by
  unfold place
  simp only [add_div, mul_div_cancel_right₀ _ (by positivity : 2*S ≠ 0), Int.floor_add_intCast,
    Int.cast_add,show ∀ a : ℝ, s+i*(2*S)-(a+i)*(2*S) = s-a*(2*S) by intro a; ring]
  rw [add_comm, zpow_add, IsometryEquiv.mul_apply]

theorem period (hs : 0 < S) (s u : ℝ) (k : ℤ) : place S (s+k*(8*S)) u = place S s u := by
  rw [show s+k*(8*S) = s+↑(4*k)*(2*S) by push_cast; ring,place_turn hs,
    zpow_mul,turn_four,one_zpow]
  rfl

theorem straight (hs : 0 < S) (hx : x ∈ Icc (S/2) (3*S/2)) (hu : |u| ≤ S/8) :
    place S x u = (x-S,S+u) := by
  have h : ⌊x/(2*S)⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg (by linarith [hx.1]) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith [hx.2])⟩
  have zero (v : ℝ) (hv : v ≤ S/8) : ramp S x v = 0 := by
    rw [ramp,max_eq_right (by linarith [hx.2]),max_eq_right (by linarith [hx.1]),sub_zero]
  simp only [place,h,Int.cast_zero,zero_mul,sub_zero,zpow_zero]
  change side S x u = _
  simp [side,along,zero _ (le_trans (le_abs_self _) hu),zero _ (le_trans (neg_le_abs _) hu)]

private lemma max_step {a b : ℝ} (hab : a ≤ b) :
    0 ≤ max b 0 - max a 0 ∧ max b 0 - max a 0 ≤ b-a := by
  refine ⟨sub_nonneg.mpr (max_le_max hab le_rfl),?_⟩
  have h := (le_abs_self _).trans (abs_max_sub_max_le_abs b a 0)
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h

private lemma step (h : x ≤ y) (u : ℝ) :
    0 ≤ ramp S y u - ramp S x u ∧ ramp S y u - ramp S x u ≤ (y-x)/2 := by
  obtain ⟨a,b⟩ := max_step (show u-(2*S-x)/4 ≤ u-(2*S-y)/4 by linarith)
  obtain ⟨c,d⟩ := max_step (show u-y/4 ≤ u-x/4 by linarith)
  unfold ramp
  constructor <;> linarith

private lemma advance (h : x ≤ y) (u : ℝ) :
    (y-x)/2 ≤ along S y u - along S x u ∧ along S y u - along S x u ≤ 2*(y-x) := by
  unfold along
  obtain ⟨a,b⟩ := step (S := S) h u
  obtain ⟨c,d⟩ := step (S := S) h (-u)
  constructor <;> linarith

private lemma zero (hx : x ∈ Icc 0 (2*S)) (hu : u ≤ 0) : ramp S x u = 0 := by
  rw [ramp,max_eq_right (by linarith [hx.2]),max_eq_right (by linarith [hx.1]),sub_zero]

lemma ends (hu : |u| ≤ S/4) :
    along S 0 u = -(S+u) ∧ along S (2*S) u = S+u := by
  have p : 0 ≤ S := by linarith [abs_nonneg u]
  have r (t : ℝ) (ht : t ≤ S/4) : ramp S 0 t = -max t 0 ∧ ramp S (2*S) t = max t 0 := by
    simp only [ramp,sub_zero,sub_self,zero_div,max_eq_right (by linarith : t-2*S/4 ≤ 0),zero_sub]
    trivial
  obtain ⟨a,b⟩ := r u ((le_abs_self _).trans hu)
  obtain ⟨c,d⟩ := r (-u) ((neg_le_abs _).trans hu)
  have eq : max u 0 - max (-u) 0 = u := by
    rcases le_total 0 u with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  unfold along
  rw [a,b,c,d]
  constructor <;> linarith

private lemma width (hu : |u| ≤ S/4) (hx : x ∈ Icc 0 (2*S)) : |along S x u| ≤ S+u := by
  obtain ⟨a,b⟩ := ends hu
  exact abs_le.mpr ⟨by linarith [(advance (S := S) hx.1 u).1,hx.1],
    by linarith [(advance (S := S) hx.2 u).1,hx.2]⟩

theorem radius (hs : 0 < S) (hu : |u| ≤ S/4) (s : ℝ) : ‖place S s u‖ = S+u := by
  obtain ⟨i,x,hx,_,eq⟩ := coords hs s u
  rw [eq,← dist_zero_right,← fix_zero i,(turn ^ i).dist_eq,dist_zero_right,Prod.norm_def]
  have le := width hu (Ico_subset_Icc_self hx)
  change max ‖along S x u‖ ‖S+u‖ = _
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ((abs_nonneg _).trans le),max_eq_right le]

private lemma vertical (S x u v : ℝ) : |ramp S x u - ramp S x v| ≤ |u-v| := by
  wlog h : v ≤ u generalizing u v
  · rw [abs_sub_comm,abs_sub_comm u]; exact this _ _ (le_of_not_ge h)
  obtain ⟨a,b⟩ := max_step (show v-(2*S-x)/4 ≤ u-(2*S-x)/4 by linarith)
  obtain ⟨c,d⟩ := max_step (show v-x/4 ≤ u-x/4 by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
  unfold ramp
  constructor <;> linarith

private lemma height (hs : 0 < S) (s u v : ℝ) :
    dist (place S s u) (place S s v) ≤ 2*|u-v| ∧
      (0 ≤ u → 0 ≤ v → dist (place S s u) (place S s v) ≤ |u-v|) := by
  let x := s-⌊s/(2*S)⌋*(2*S)
  have hx : x ∈ Icc 0 (2*S) := by
    have pos : 0 < 2*S := by positivity
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ pos).mp (Int.floor_le _)),?_⟩
    unfold x
    linarith only [(div_lt_iff₀ pos).mp (Int.lt_floor_add_one (s/(2*S)))]
  simp only [place,IsometryEquiv.dist_eq,side,Prod.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub]
  change max |along S x u-along S x v| |u-v| ≤ _ ∧ _
  obtain ⟨a,b⟩ := abs_le.mp (vertical S x u v)
  have h := vertical S x (-u) (-v)
  rw [neg_sub_neg,abs_sub_comm v] at h
  obtain ⟨c,d⟩ := abs_le.mp h
  refine ⟨max_le (abs_le.mpr ?_) (by linarith [abs_nonneg (u-v)]),fun hu hv => max_le ?_ le_rfl⟩
  · unfold along; constructor <;> linarith
  change |along S x u - along S x v| ≤ _
  rw [along,along,zero hx (neg_nonpos.mpr hu),zero hx (neg_nonpos.mpr hv),sub_zero,sub_zero,
    add_sub_add_left_eq_sub]
  exact vertical _ _ _ _

private lemma around (hs : 0 < S) (hu : |u| ≤ S/4) (s t : ℝ) :
    dist (place S s u) (place S t u) ≤ 2*|s-t| := by
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm,abs_sub_comm]; exact this _ _ (le_of_not_ge h)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  obtain ⟨i,x,hx,hxi,eq⟩ := coords hs s u
  obtain ⟨j,y,hy,hyj,eq'⟩ := coords hs t u
  have mono : i ≤ j := by
    by_contra! lt
    have le : (j:ℝ) + 1 ≤ i := by exact_mod_cast Int.add_one_le_of_lt lt
    linarith only [mul_le_mul_of_nonneg_right le hs.le,hxi,hyj,hx.1,hy.2,h]
  rcases mono.eq_or_lt with rfl|lt
  · rw [eq,eq',IsometryEquiv.dist_eq,Prod.dist_eq,side,side]
    simp only [dist_self]
    have le : x ≤ y := by linarith only [hxi,hyj,h]
    obtain ⟨a,b⟩ := advance (S := S) le u
    change max (dist (along S x u) (along S y u)) 0 ≤ _
    rw [Real.dist_eq]
    exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith)
  rcases (Int.add_one_le_of_lt lt).eq_or_lt with e|skip
  · subst j
    rw [Int.cast_add,Int.cast_one] at hyj
    rw [eq,eq',zpow_add,zpow_one,IsometryEquiv.mul_apply,IsometryEquiv.dist_eq]
    change max (dist (along S x u) (S+u)) (dist (S+u) (-(along S y u))) ≤ _
    rw [Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
    obtain ⟨a,b⟩ := ends hu
    obtain ⟨c,d⟩ := advance (S := S) hx.2.le u
    obtain ⟨e,f⟩ := advance (S := S) hy.1 u
    constructor <;> constructor <;> linarith [hx.2,hy.1]
  have le : (i:ℝ) + 1 + 1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt skip
  apply (dist_le_norm_add_norm _ _).trans
  rw [radius hs hu,radius hs hu]
  linarith only [hx.2,hy.1,hxi,hyj,mul_le_mul_of_nonneg_right le hs.le,hu,le_abs_self u,hs]

theorem upper (hs : 0 < S) (hu : |u| ≤ S/4) (v s t : ℝ) :
    dist (place S s u) (place S t v) ≤ 4*dist (s,u) (t,v) := by
  rw [show dist (s,u) (t,v) = max (dist s t) (dist u v) from Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  linarith only [dist_triangle (place S s u) (place S t u) (place S t v),around hs hu s t,
    (height hs t u v).1,le_max_left |s-t| |u-v|,le_max_right |s-t| |u-v|]

private def rate (u : ℝ) := if 0 ≤ u then (1:ℝ) else 1/2

private lemma rate_pos (u : ℝ) : 0 < rate u := by unfold rate; split <;> norm_num

private lemma lower (hx : x ∈ Icc 0 (2*S)) (hy : y ∈ Icc 0 (2*S)) (h : x ≤ y) (u : ℝ) :
    rate u*(y-x) ≤ along S y u - along S x u := by
  rw [rate]; split
  next hp =>
    rw [along,along,zero hx (neg_nonpos.mpr hp),zero hy (neg_nonpos.mpr hp)]
    linarith only [(step (S := S) h u).1]
  linarith only [(advance (S := S) h u).1]

private lemma same_level (hs : 0 < S) (hu : |u| ≤ S/4) (s t : ℝ) :
    ∃ k : ℤ, rate u * |s+k*(8*S)-t| ≤ 2*dist (place S s u) (place S t u) := by
  obtain ⟨i,x,hx,hxi,eq⟩ := coords hs s u
  obtain ⟨j,y,hy,hyj,eq'⟩ := coords hs t u
  obtain ⟨r,k,lo,hi,e⟩ : ∃ r k : ℤ, 0 ≤ r ∧ r < 4 ∧ j = i+r+4*k :=
    ⟨(j-i)%4,(j-i)/4,Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide),by omega⟩
  have diff : s+k*(8*S)-t = x-y-r*(2*S) := by
    rw [hxi,hyj,e]; push_cast; ring
  have back : s+(↑(k+1):ℝ)*(8*S)-t = x-y+(4-r)*(2*S) := by
    rw [hxi,hyj,e]; push_cast; ring
  rw [eq,eq',e,periodic_pow,zpow_add,IsometryEquiv.mul_apply,IsometryEquiv.dist_eq]
  have X := Ico_subset_Icc_self hx
  have Y := Ico_subset_Icc_self hy
  have L : (0:ℝ) ∈ Icc 0 (2*S) := ⟨le_rfl,by positivity⟩
  have R : 2*S ∈ Icc 0 (2*S) := ⟨by positivity,le_rfl⟩
  obtain ⟨a,b⟩ := ends hu
  have xp := hx.1
  have yp := hy.1
  have xl := hx.2
  have yl := hy.2
  interval_cases r
  · refine ⟨k,?_⟩
    rw [diff,Int.cast_zero,zero_mul,sub_zero,zpow_zero]
    change _ ≤ 2*dist (side S x u) (side S y u)
    rw [Prod.dist_eq,Real.dist_eq]
    have m := le_max_left |along S x u-along S y u| (dist (S+u) (S+u))
    change _ ≤ 2*max |along S x u-along S y u| (dist (S+u) (S+u))
    rcases le_total x y with h|h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [m,lower X Y h u,neg_le_abs (along S x u-along S y u),
        abs_nonneg (along S x u-along S y u)]
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [m,lower Y X h u,le_abs_self (along S x u-along S y u),
      abs_nonneg (along S x u-along S y u)]
  · refine ⟨k,?_⟩
    rw [diff,Int.cast_one,one_mul,abs_of_nonpos (by linarith : x-y-2*S ≤ 0),zpow_one]
    change _ ≤ 2 * max (dist (along S x u) (S+u)) (dist (S+u) (-(along S y u)))
    rw [Real.dist_eq,Real.dist_eq]
    linarith only [lower X R xl.le u,lower L Y yp u,a,b,neg_le_abs (along S x u-(S+u)),
      le_abs_self (S+u- -(along S y u)),
      le_max_left |along S x u-(S+u)| |S+u- -(along S y u)|,
      le_max_right |along S x u-(S+u)| |S+u- -(along S y u)|]
  · rw [zpow_ofNat,pow_two,IsometryEquiv.mul_apply]
    change ∃ l : ℤ, rate u * |s+l*(8*S)-t| ≤
      2 * max (dist (along S x u) (-(along S y u))) (dist (S+u) (-(S+u)))
    have reach : rate u * (4*S) ≤ 2 * dist (S+u) (-(S+u)) := by
      rw [Real.dist_eq,rate]; split <;> linarith [le_abs_self (S+u- -(S+u)),neg_le_abs u]
    obtain ⟨l,hl⟩ : ∃ l : ℤ, |s+l*(8*S)-t| ≤ 4*S := by
      rcases le_total y x with h|h
      · refine ⟨k,?_⟩; rw [diff,abs_le]; norm_num; constructor <;> linarith
      refine ⟨k+1,?_⟩; rw [back,abs_le]; norm_num; constructor <;> linarith
    exact ⟨l,(mul_le_mul_of_nonneg_left hl (rate_pos u).le).trans
      (reach.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))⟩
  refine ⟨k+1,?_⟩
  rw [back,zpow_ofNat,show turn^3 = turn*(turn*turn) by rw [pow_succ,pow_two,mul_assoc], IsometryEquiv.mul_apply,
    IsometryEquiv.mul_apply]
  change _ ≤ 2 * max (dist (along S x u) (-(S+u))) (dist (S+u) (- -along S y u))
  rw [Real.dist_eq,Real.dist_eq,neg_neg,show (4-(↑(3:ℤ):ℝ)) = 1 by norm_num,one_mul,
    abs_of_nonneg (by linarith : 0 ≤ x-y+2*S)]
  linarith only [lower L X xp u,lower Y R yl.le u,a,b,le_abs_self (along S x u- -(S+u)),
    le_abs_self (S+u-along S y u), le_max_left |along S x u- -(S+u)| |S+u-along S y u|,
    le_max_right |along S x u- -(S+u)| |S+u-along S y u|]

theorem identify (hs : 0 < S) (hu : |u| ≤ S/4) (hv : |v| ≤ S/4) :
    place S s u = place S t v ↔ u = v ∧ ∃ k : ℤ, s+k*(8*S) = t := by
  constructor
  · intro eq
    have he := congrArg norm eq
    rw [radius hs hu,radius hs hv,add_right_inj] at he
    subst v
    obtain ⟨k,h⟩ := same_level hs hu s t
    rw [eq,dist_self,mul_zero] at h
    exact ⟨rfl,k,sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right h (rate_pos u)) (abs_nonneg _)))⟩
  rintro ⟨rfl,k,rfl⟩
  exact (period hs _ _ _).symm

theorem inverse (hs : 0 < S) (hu : u ∈ Icc 0 (S/8)) (hv : v ∈ Icc 0 (S/8)) (s t : ℝ) :
    ∃ k : ℤ, dist (s+k*(8*S),u) (t,v) ≤ 4*dist (place S s u) (place S t v) := by
  have u' : |u| ≤ S/4 := (abs_of_nonneg hu.1).trans_le (by linarith [hu.2])
  have v' : |v| ≤ S/4 := (abs_of_nonneg hv.1).trans_le (by linarith [hv.2])
  have h := abs_norm_sub_norm_le (place S s u) (place S t v)
  rw [radius hs u',radius hs v',add_sub_add_left_eq_sub,← dist_eq_norm] at h
  obtain ⟨k,hk⟩ := same_level hs u' s t
  rw [rate,ite_eq_left hu.1,one_mul] at hk
  refine ⟨k,?_⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  have hi := (height hs t u v).2 hu.1 hv.1
  rw [dist_comm] at hi
  have tri := dist_triangle (place S s u) (place S t v) (place S t u)
  exact max_le (by linarith only [tri,h,hi,hk]) (by linarith only [h,abs_nonneg (u-v)])

theorem continuous {X : Type*} [TopologicalSpace X] {s u : X → ℝ} (hs : 0 < S)
    (cs : Continuous s) (cu : Continuous u) (inside : ∀ x, |u x| ≤ S/4) :
    Continuous (fun x => place S (s x) (u x)) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p => place S p.1 p.2
  have lip : LipschitzOnWith 4 f {p | |p.2| ≤ S/4} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q _
    simpa only [NNReal.coe_ofNat] using upper hs hp q.2 p.1 q.1
  exact lip.continuousOn.comp_continuous (cs.prodMk cu) inside

def marks {n : ℕ} (S : ℝ) (p : Fin n → ℝ × ℝ) (i : Fin n) := place S (p i).1 (p i).2

/-- Translate the abstract motion into actual spatial strands. This
conclusion can be used in `Atlas.Joint` via the `Pipes` gluing rules. -/
theorem pipes {n : ℕ} {r : ℝ → Fin n → ℝ × ℝ} (hs : 0 < S) (T : Set ℝ)
    (rim : ∀ t, Rim S 4 (r t)) (speed : ∀ s t i, dist (r s i) (r t i) ≤ 16*|s-t|) :
    Pipes (prism T (fun t => marks S (r t))) := by
  apply Pipes.straight
  · intro s _ t _ i
    have hu := ((rim s).bounds i).2
    have h : |(r s i).2| ≤ S/4 := (abs_of_nonneg hu.1).trans_le (by linarith [hu.2])
    refine (upper hs h _ _ _).trans ?_
    linarith only [speed s t i]
  intro t _ i j ne
  obtain ⟨k,hk⟩ := inverse hs ((rim t).bounds i).2 ((rim t).bounds j).2 (r t i).1 (r t j).1
  unfold marks
  linarith only [((rim t).separated hs i j ne k).trans hk]

#print axioms identify
#print axioms inverse
#print axioms pipes

end Diao.Square
end
