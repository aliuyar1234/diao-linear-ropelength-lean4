module

public import Diao.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
From local separator counts to a finite tree of boxes, starting in a
cube. The relation `cut` is arbitrary: the construction must use cuts it
allows. No assumption about packing whole trees is made. The existence of
the topological cuts and the drawings *inside* the allotted boxes and gaps
are not part of this statement.
-/

@[expose] public section

open Filter Real Set

noncomputable section
namespace Diao

structure Counts where
  crossings : ℕ
  ends : ℕ
  windows : ℕ

def Counts.weight (s : Counts) : ℝ :=
  s.crossings + (s.ends:ℝ)^(7/4:ℝ) + (s.windows:ℝ)^(84:ℝ)

/-- Counts strictly on one side, prior to the detours of the cycle. -/
def Side (s t : Counts) (m W : ℝ) : Prop :=
  ∃ a b c : ℕ, b ≤ s.ends ∧ c ≤ s.windows ∧
    W = a + b*(s.ends:ℝ)^(3/4:ℝ) + c*(s.windows:ℝ)^(83:ℝ) ∧
    (t.crossings:ℝ) ≤ a + 64*m^(1/2:ℝ) ∧ (t.ends:ℝ) ≤ b + 576*m^(1/2:ℝ) ∧
    t.windows ≤ c+1

variable {P : Type*}

def Separator (size : P → Counts) (cut : P → P → P → Prop) : Prop :=
  ∀ (p : P) (m : ℝ), 1 ≤ m → (size p).weight ≤ m →
    ∃ l r W₁ W₂, cut p l r ∧ W₁ + W₂ ≤ m ∧ W₁ ≤ 2*m/3 ∧ W₂ ≤ 2*m/3 ∧
      Side (size p) (size l) m W₁ ∧ Side (size p) (size r) m W₂

def rows (m : ℝ) : ℕ := ⌈m^(2/7:ℝ)⌉₊
def gap (s : Counts) (m : ℝ) : ℝ := 1000 * ((s.windows:ℝ)+2) * (1000*rows m)

structure Box where
  x : ℝ
  y : ℝ
  z : ℝ

def cube (d : ℝ) : Box := ⟨d,d,d⟩

structure Box.Fits (b : Box) (A m : ℝ) : Prop where
  volume : A * V m ≤ b.x * b.y * b.z
  aspect : ∃ d > 0, b.x ∈ Icc d (8*d) ∧ b.y ∈ Icc d (8*d) ∧ b.z ∈ Icc d (8*d)

/-- Only cyclic permutations of the axes are used. -/
def Box.First (b c : Box) : Prop :=
  (c = b ∨ c = ⟨b.y,b.z,b.x⟩ ∨ c = ⟨b.z,b.x,b.y⟩) ∧ c.y ≤ c.x ∧ c.z ≤ c.x

def Box.child (b : Box) (m u v : ℝ) : Box :=
  ⟨u/(u+v) * (1-4*trim m) * b.x, (1-2*trim m) * b.y, (1-2*trim m) * b.z⟩

def Scale (m u : ℝ) : Prop :=
  m/4 ≤ u ∧ u ≤ 3/4*m ∧ rows m ≤ 4*rows u ∧ rows u ≤ rows m

def Node (s : Counts) (A m : ℝ) (b : Box) : Prop :=
  1 ≤ m ∧ s.weight ≤ m ∧ (s.ends:ℝ) ≤ (rows m:ℝ)^2 ∧ b.Fits A m

/-- A finite layout certificate: no cut below the threshold and no leaf
above it. At a branch the subboxes share the two trimmed transverse sides;
their lengths divide the remaining axial interval in ratio `u : v`.
`1000 * gap` is required in *each* outside slab and half the central gap. -/
inductive Layout (size : P → Counts) (cut : P → P → P → Prop) (A M : ℝ) :
    P → ℝ → Box → Prop
  | leaf {p m b} : Node (size p) A m b → m < M → Layout size cut A M p m b
  | branch {p l r m b c u v} : Node (size p) A m b → M ≤ m → cut p l r → b.First c →
      Scale m u → Scale m v → 0 < trim m → trim m ≤ 1/8 →
      1000 * gap (size p) m ≤ trim m * min c.x (min c.y c.z) →
      Layout size cut A M l u (c.child m u v) → Layout size cut A M r v (c.child m v u) →
      Layout size cut A M p m b

variable {s t : Counts} {b : Box} {A m u v W : ℝ}

private lemma Side.charged (h : Side s t m W) (hm : 1 ≤ m) (hw : s.weight ≤ m) :
    t.weight ≤ W + fee 576 * m^(83/84:ℝ) := by
  obtain ⟨a,b,c,hb,hc,rfl,hv,hp,hh⟩ := h
  unfold Counts.weight at hw ⊢
  apply cut_charge hm (by norm_num) (Nat.cast_nonneg b) (Nat.cast_nonneg c)
    (Nat.cast_le.mpr hb) (Nat.cast_le.mpr hc) _ (by positivity) (by positivity) _ hp
  · exact_mod_cast hh
  · linarith only [hw, Nat.cast_nonneg (α := ℝ) s.crossings]
  linarith only [hv, rpow_nonneg (show 0 ≤ m by linarith) (1/2:ℝ)]

private lemma ends_fit (hw : s.weight ≤ m) : (s.ends:ℝ) ≤ (rows m:ℝ)^2 := by
  have he : (s.ends:ℝ)^(7/4:ℝ) ≤ m := by
    unfold Counts.weight at hw
    linarith only [hw, Nat.cast_nonneg (α := ℝ) s.crossings,
      rpow_nonneg (Nat.cast_nonneg s.windows) (84:ℝ)]
  have hn : 0 ≤ (s.ends:ℝ) := by positivity
  have hm := (rpow_nonneg hn _).trans he
  have h := rpow_le_rpow (rpow_nonneg hn _) he (show (0:ℝ) ≤ 4/7 by norm_num)
  rw [← rpow_mul hn, show (7/4:ℝ)*(4/7)=1 by norm_num, rpow_one] at h
  apply h.trans
  rw [show (4/7:ℝ) = (2/7:ℝ)*(↑(2:ℕ):ℝ) by norm_num, rpow_mul_natCast hm]
  exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _

private lemma scale (hm : 1 ≤ m) (lo : m/4 ≤ u) (hi : u ≤ 3/4*m) : Scale m u := by
  have hu : 0 < u := by linarith
  have hm0 : 0 < m := by linarith
  refine ⟨lo,hi,Nat.ceil_le.mpr ?_,Nat.ceil_mono
    (rpow_le_rpow hu.le (by linarith : u ≤ m) (by norm_num))⟩
  unfold rows
  push_cast
  calc
    m^(2/7:ℝ) ≤ (4*u)^(2/7:ℝ) := rpow_le_rpow hm0.le (by linarith) (by norm_num)
    _ = (4:ℝ)^(2/7:ℝ) * u^(2/7:ℝ) := mul_rpow (by norm_num) hu.le
    _ ≤ 4 * ↑⌈u^(2/7:ℝ)⌉₊ := mul_le_mul
      (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (Nat.le_ceil _) (by positivity)
      (by norm_num)

private lemma Box.orient (h : b.Fits A m) : ∃ c, b.First c ∧ c.Fits A m := by
  obtain ⟨d,hd,x,y,z⟩ := h.aspect
  have cy : (Box.mk b.y b.z b.x).Fits A m :=
    ⟨h.volume.trans_eq (by dsimp; ring), d,hd,y,z,x⟩
  have cz : (Box.mk b.z b.x b.y).Fits A m :=
    ⟨h.volume.trans_eq (by dsimp; ring), d,hd,z,x,y⟩
  rcases le_total b.x b.y with hxy | hyx
  · rcases le_total b.y b.z with hyz | hzy
    · exact ⟨_,⟨.inr (.inr rfl),hxy.trans hyz,hyz⟩,cz⟩
    exact ⟨_,⟨.inr (.inl rfl),hzy,hxy⟩,cy⟩
  rcases le_total b.x b.z with hxz | hzx
  · exact ⟨_,⟨.inr (.inr rfl),hxz,hyx.trans hxz⟩,cz⟩
  exact ⟨b,⟨.inl rfl,hyx,hzx⟩,h⟩

private lemma side_lower {x y z : ℝ} (hm : 1 ≤ m) (hx : 0 < x) (hz : 0 < z)
    (hyx : y ≤ 8*x) (hzx : z ≤ 8*x) (hv : m/2 ≤ x*y*z) : (m/128)^(1/3:ℝ) ≤ x := by
  have he : m/128 ≤ x^3 := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hyx hx.le) hzx hz.le (by positivity)
    linarith only [h,hv]
  have hp := rpow_le_rpow (by linarith : 0 ≤ m/128) he (show (0:ℝ) ≤ 1/3 by norm_num)
  rwa [← rpow_natCast_mul hx.le, show (↑(3:ℕ):ℝ)*(1/3)=1 by norm_num, rpow_one] at hp

private lemma Box.Fits.shortest (h : b.Fits A m) (ha : 1 ≤ A) (hm : 1 ≤ m) :
    (m/128)^(1/3:ℝ) ≤ min b.x (min b.y b.z) := by
  have hv : m/2 ≤ V m := by
    have hpow := rpow_le_one_of_one_le_of_nonpos hm (show -(1/168:ℝ) ≤ 0 by norm_num)
    unfold V
    nlinarith
  have vol := hv.trans ((le_mul_of_one_le_left (by linarith : 0 ≤ V m) ha).trans h.volume)
  obtain ⟨d,hd,⟨hx,x⟩,⟨hy,y⟩,⟨hz,z⟩⟩ := h.aspect
  have px := hd.trans_le hx
  have py := hd.trans_le hy
  have pz := hd.trans_le hz
  refine le_min (side_lower hm px pz (by linarith) (by linarith) vol) (le_min ?_ ?_)
  · exact side_lower (y := b.z) hm py px (by linarith) (by linarith)
      (vol.trans_eq (by ring))
  exact side_lower (y := b.x) hm pz py (by linarith) (by linarith) (vol.trans_eq (by ring))

private lemma Box.Fits.child_fits (h : b.Fits A m) (ha : 1 ≤ A) (hm : 1 ≤ m)
    (hy : b.y ≤ b.x) (hz : b.z ≤ b.x) (ht : trim m ≤ 1/8)
    (hu : Scale m u) (hv : Scale m v) (hroom : V u ≤ u/(u+v)*usable m) :
    (b.child m u v).Fits A u := by
  have ht0 : 0 ≤ trim m := by unfold trim; positivity
  have ht2 : 0 < 1 - 2*trim m := by linarith
  have ht4 : 0 < 1 - 4*trim m := by linarith
  have pu : 0 < u := by linarith only [hm,hu.1]
  have pv : 0 < v := by linarith only [hm,hv.1]
  have hlo : 1/4 ≤ u/(u+v) := (le_div_iff₀ (by positivity)).mpr (by linarith [hu.1,hv.2.1])
  have hhi : u/(u+v) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  constructor
  · have vol := mul_le_mul_of_nonneg_left h.volume
      (show 0 ≤ u/(u+v)*(1-4*trim m)*(1-2*trim m)^2 by positivity)
    refine (mul_le_mul_of_nonneg_left hroom (by linarith : 0 ≤ A)).trans ?_
    unfold usable
    dsimp [Box.child]
    linarith only [vol]
  obtain ⟨d,hd,⟨dx,xd⟩,⟨dy,_⟩,⟨dz,_⟩⟩ := h.aspect
  have px := hd.trans_le dx
  have hl : (1-2*trim m)/8 ≤ u/(u+v)*(1-4*trim m) := by
    linarith only [mul_le_mul_of_nonneg_right hlo ht4.le,ht,ht0]
  have hh : u/(u+v)*(1-4*trim m) ≤ 1-2*trim m := by
    linarith only [mul_le_mul_of_nonneg_right hhi ht4.le,ht0]
  refine ⟨(1-2*trim m)*(b.x/8),by positivity,?_,?_,?_⟩
  · dsimp [Box.child, mem_Icc]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_right hl px.le],
      by linarith only [mul_le_mul_of_nonneg_right hh px.le]⟩
  · dsimp [Box.child, mem_Icc]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) ht2.le,
      by linarith only [mul_le_mul_of_nonneg_left hy ht2.le]⟩
  dsimp [Box.child, mem_Icc]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) ht2.le,
    by linarith only [mul_le_mul_of_nonneg_left hz ht2.le]⟩

/-- The threshold is common to all piece families, drawings and volume factors. -/
theorem layout_exists : ∃ M ≥ (4:ℝ), ∀ {P : Type*} {size : P → Counts}
    {cut : P → P → P → Prop}, Separator size cut → ∀ {B n : ℝ} {p : P}, 1 ≤ B → 1 ≤ n →
      (size p).weight ≤ n → Layout size cut (B^3) M p n (cube (B*n^(1/3:ℝ))) := by
  obtain ⟨M,threshold⟩ := eventually_atTop.1 ((eventually_ge_atTop (4:ℝ)).and
    ((proportional_room (fee 576) (fee_nonneg (by norm_num))).and gap_width))
  refine ⟨M,(threshold _ le_rfl).1,?_⟩
  intro P size cut sep B n p hB hn hp
  have ha : 1 ≤ B^3 := one_le_pow₀ hB
  have build (k : ℕ) : ∀ {q : P} {m : ℝ} {b : Box}, m ≤ k → 1 ≤ m →
      (size q).weight ≤ m → b.Fits (B^3) m → Layout size cut (B^3) M q m b := by
    induction k with
    | zero => intro q m b hk hm; simp at hk; linarith
    | succ k ih =>
      intro q m b hk hm hw fit
      have node : Node (size q) (B^3) m b := ⟨hm,hw,ends_fit hw,fit⟩
      rcases lt_or_ge m M with stop | go
      · exact .leaf node stop
      obtain ⟨h4,room,width⟩ := threshold m go
      obtain ⟨l,r,W₁,W₂,ok,hs,h₁,h₂,cl,cr⟩ := sep q m hm hw
      let u := max (size l).weight (m/4)
      let v := max (size r).weight (m/4)
      obtain ⟨hu,hv,lu,lv,ht,ru,rv⟩ := room hs h₁ h₂ (cl.charged hm hw) (cr.charged hm hw)
      have su : Scale m u := scale hm (le_max_right _ _) lu
      have sv : Scale m v := scale hm (le_max_right _ _) lv
      obtain ⟨c,first,fc⟩ := Box.orient fit
      have ht0 : 0 < trim m := by unfold trim; positivity
      rw [Nat.cast_succ] at hk
      refine .branch (l := l) (r := r) node go ok first su sv ht0 ht ?_
        (ih (by linarith only [hk,h4,lu]) hu (le_max_left _ _)
          (fc.child_fits ha hm first.2.1 first.2.2 ht su sv ru))
        (ih (by linarith only [hk,h4,lv]) hv (le_max_left _ _)
          (fc.child_fits ha hm first.2.1 first.2.2 ht sv su (by rw [add_comm v u]; exact rv)))
      have wh : ((size q).windows:ℝ)^(84:ℝ) ≤ m := by
        unfold Counts.weight at hw
        linarith only [hw, Nat.cast_nonneg (α := ℝ) (size q).crossings,
          rpow_nonneg (Nat.cast_nonneg (size q).ends) (7/4:ℝ)]
      exact (width (Nat.cast_nonneg _) wh (Nat.cast_nonneg (rows m))
        (Nat.ceil_lt_add_one (by positivity)).le).trans
        (mul_le_mul_of_nonneg_left (fc.shortest ha hm) ht0.le)
  apply build ⌈n⌉₊ (Nat.le_ceil n) hn hp
  constructor
  · have hpow : (n^(1/3:ℝ))^3 = n := by
      rw [← rpow_mul_natCast (by linarith : 0 ≤ n),
        show (1/3:ℝ)*(↑(3:ℕ):ℝ) = 1 by norm_num, rpow_one]
    have hv : V n ≤ n := mul_le_of_le_one_right (by linarith) (sub_le_self _ (by positivity))
    dsimp [cube]
    refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ B^3)).trans_eq ?_
    calc
      _ = B^3 * (n^(1/3:ℝ))^3 := by rw [hpow]
      _ = _ := by ring
  have hd : 0 < B*n^(1/3:ℝ) := by positivity
  have hr : B*n^(1/3:ℝ) ∈ Icc (B*n^(1/3:ℝ)) (8*(B*n^(1/3:ℝ))) := ⟨le_rfl, by linarith⟩
  exact ⟨_,hd,hr,hr,hr⟩

#print axioms layout_exists

end Diao
end
