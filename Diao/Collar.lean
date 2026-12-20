module

public import Diao.Belt

/-!
An embedded, two-sided annular collar. Its thickness coordinate is
topological: it measures travel along a chart fibre, not the shortest
distance to the middle surface. Only the middle tracks have to obey the
metric packing estimates. The two terminal maps are on all of each
section and can be specified before moving any of the marks.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Belt

variable {n : ℕ} {S d : ℝ} {p q : Fin n → ℝ × ℝ}

def middle : unitInterval := ⟨1/2,by norm_num⟩

def depth (S : ℝ) (w : unitInterval) : ℝ := ((w:ℝ)-1/2)*S/4

def level (S : ℝ) (z : unitInterval) : ℝ := 5*S*z

def band (S : ℝ) (p : Fin n → ℝ × ℝ) (h : ℝ → ℝ) (x : ℝ) (w : unitInterval) :=
  Square.place S (abscissa S p x) (h x + depth S w)

def tracks (n : ℕ) : Set (Domain n) :=
  ⋃ i : Fin n, range (fun z : unitInterval => (((i.val:ℝ) : AddCircle (period n)),middle,z))

private lemma inside (hs : 0 < S) {u : ℝ} (hu : u ∈ Icc 0 (S/8)) (w : unitInterval) :
    |u + depth S w| ≤ S/4 := by
  have hw := mul_le_mul_of_nonneg_right w.property.2 hs.le
  have low := mul_nonneg w.property.1 hs.le
  rw [abs_le,depth]
  constructor <;> linarith [hu.1,hu.2]

lemma bounds (hs : 0 < S) {h : ℝ → ℝ} (x : ℝ) (hx : h x ∈ Icc 0 (S/8)) (w : unitInterval) :
    ‖band S p h x w‖ ≤ 2*S := by
  rw [band,Square.radius hs (inside hs hx w)]
  linarith only [hs, ((le_abs_self _).trans (inside hs hx w))]

private lemma band_inj (hs : 0 < S) (hp : Rim S d p) {h : ℝ → ℝ} (hh : ∀ x, h x ∈ Icc 0 (S/8))
    {x y : ℝ} (hx : x ∈ Ico 0 (period n)) (hy : y ∈ Ico 0 (period n)) {w v : unitInterval}
    (e : band S p h x w = band S p h y v) : x = y ∧ w = v := by
  obtain ⟨eq,k,hk⟩ := (Square.identify hs (inside hs (hh x) w) (inside hs (hh y) v)).mp e
  obtain rfl := identify hs hp hx hy hk
  rw [add_right_inj,depth,depth] at eq
  exact ⟨rfl,Subtype.ext (sub_left_inj.mp (mul_right_cancel₀ hs.ne'
    ((div_left_inj₀ (by norm_num : (4:ℝ) ≠ 0)).mp eq)))⟩

private lemma atLevel_cont {X : Type*} [TopologicalSpace X] {f : X → ℝ × ℝ} {t : X → ℝ}
    (hf : Continuous f) (ht : Continuous t) : Continuous fun x => atLevel (f x) (t x) := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf.fst
  · exact hf.snd
  exact ht

private lemma rep (x : AddCircle (period n)) :
    ∃ s ∈ Ico (0:ℝ) (period n), (s : AddCircle (period n)) = x := by
  let _ : Fact (0 < period n) := ⟨pos _⟩
  exact ⟨_,by simpa using (AddCircle.equivIco (period n) 0 x).property,AddCircle.coe_equivIco⟩

/-- This extension also works for time intervals on which a row is
being reversed. `Rim S 0` only tests order and the coordinate ranges. -/
theorem embed (hs : 0 < S) {r : unitInterval → Fin n → ℝ × ℝ}
    (hr : ∀ z, Rim S d (r z)) (cr : ∀ i, Continuous (fun z => r z i))
    {h : unitInterval → ℝ → ℝ} (ch : Continuous (uncurry h))
    (wrap : ∀ z, h z (period n) = h z 0) (small : ∀ z x, h z x ∈ Icc 0 (S/8)) :
    ∃ F : Domain n → Space, IsClosedEmbedding F ∧
      ∀ x ∈ Ico 0 (period n), ∀ w z : unitInterval,
        F (x,w,z) = atLevel (band S (r z) (h z) x w) (level S z) := by
  let _ : Fact (0 < period n) := ⟨pos _⟩
  let a (p : ℝ × unitInterval × unitInterval) :=
    atLevel (band S (r p.2.2) (h p.2.2) p.1 p.2.1) (level S p.2.2)
  have ca : Continuous a := by
    apply atLevel_cont _ (by unfold level; fun_prop)
    have X := (coord_cont S (p := fun p : ℝ × unitInterval × unitInterval => r p.2.2)
      (fun i => (cr i).comp continuous_snd.snd) continuous_fst).1
    have U : Continuous (fun p : ℝ × unitInterval × unitInterval => h p.2.2 p.1 + depth S p.2.1) :=
      (ch.comp (continuous_snd.snd.prodMk continuous_fst)).add (by unfold depth; fun_prop)
    exact Square.continuous hs X U (fun p => inside hs (small _ _) _)
  let A := (⟨a,ca⟩ : C(ℝ × unitInterval × unitInterval,Space)).curry
  have close : A 0 = A (period n) := by
    ext ⟨w,z⟩ : 1
    change atLevel (band _ _ _ _ _) _ = atLevel (band _ _ _ _ _) _
    have eq := Square.period hs (abscissa S (r z) 0) (h z 0 + depth S w) 1
    rw [Int.cast_one,one_mul] at eq
    rw [band,band,(seam S (r z)).1,wrap,eq]
  let B : C(AddCircle (period n),C(unitInterval × unitInterval,Space)) :=
    ⟨AddCircle.liftIco (period n) 0 A,AddCircle.liftIco_zero_continuous close A.continuous.continuousOn⟩
  have formula (x : ℝ) (hx : x ∈ Ico 0 (period n)) (w z : unitInterval) :
      B.uncurry (x,w,z) = atLevel (band S (r z) (h z) x w) (level S z) :=
    DFunLike.congr_fun (AddCircle.liftIco_zero_coe_apply (f := A) hx) (w,z)
  refine ⟨B.uncurry,B.uncurry.continuous.isClosedEmbedding ?_,formula⟩
  rintro ⟨x,w,z⟩ ⟨y,v,t⟩ eq
  obtain ⟨x,hx,rfl⟩ := rep x
  obtain ⟨y,hy,rfl⟩ := rep y
  rw [formula x hx,formula y hy] at eq
  have e : level S z = level S t := congrArg (fun p : Space => p 2) eq
  obtain rfl : z = t := Subtype.ext (mul_left_cancel₀ (by positivity : 5*S ≠ 0) e)
  have E : band S (r z) (h z) x w = band S (r z) (h z) y v :=
    Prod.ext (congrArg (fun p : Space => p 0) eq) (congrArg (fun p : Space => p 1) eq)
  obtain ⟨rfl,rfl⟩ := band_inj hs (hr _) (small _) hx hy E
  rfl

private def delay (S t : ℝ) := min (max (t-S) 0) (3*S)

private lemma early (hs : 0 < S) {t : ℝ} (ht : t ≤ S) : delay S t = 0 := by
  rw [delay,max_eq_right (sub_nonpos.mpr ht),min_eq_left (by positivity)]

private lemma late {t : ℝ} (ht : 4*S ≤ t) : delay S t = 3*S :=
  min_eq_right (le_trans (by linarith : 3*S ≤ t-S) (le_max_left _ _))

private def clip (S x : ℝ) := min (max x 0) (S/8)

private lemma clip_eq {x : ℝ} (h : x ∈ Icc 0 (S/8)) : clip S x = x := by
  rw [clip,max_eq_left h.1,min_eq_left h.2]

structure Product (f : Profile S p) (g : Profile S q) (F : Domain n → Space) : Prop where
  embedded : IsClosedEmbedding F
  size : ∀ a, ‖(F a 0,F a 1)‖ ≤ 2*S ∧ F a 2 = level S a.2.2
  start : ∀ x ∈ Ico 0 (period n), ∀ w z : unitInterval, level S z ≤ S →
    F (x,w,z) = atLevel (band S p f.value x w) (level S z)
  finish : ∀ x ∈ Ico 0 (period n), ∀ w z : unitInterval, 4*S ≤ level S z →
    F (x,w,z) = atLevel (band S q g.value x w) (level S z)

/-- Change the interpolated height away from the marks to impose the
given end profiles. Differences from the piecewise linear interpolants
vanish at all labels, regardless of the motion of their abscissas. -/
theorem thicken (hs : 0 < S) (f : Profile S p) (g : Profile S q)
    {r : ℝ → Fin n → ℝ × ℝ} (hr : ∀ t, Rim S d (r t))
    (cr : ∀ i, Continuous (fun t => r t i)) (left : ∀ t ≤ S, r t = p)
    (right : ∀ t ≥ 4*S, r t = q) :
    ∃ F, Product f g F ∧ F '' tracks n = prism (Icc 0 (5*S)) (fun t => Square.marks S (r t)) := by
  let c := fun z : unitInterval => r (level S z)
  let b := fun z : unitInterval => delay S (level S z)/(3*S)
  let h (z : unitInterval) (x : ℝ) := clip S (ordinate S (c z) x +
    (1-b z)*(f.value x-ordinate S p x) + b z*(g.value x-ordinate S q x))
  have cc (i : Fin n) : Continuous (fun z => c z i) := (cr i).comp (by unfold level; fun_prop)
  have ch : Continuous (uncurry h) := by
    have co (a : unitInterval → Fin n → ℝ × ℝ) (ca : ∀ i, Continuous (fun z => a z i)) :
        Continuous (fun u : unitInterval × ℝ => ordinate S (a u.1) u.2) :=
      (coord_cont S (p := fun u : unitInterval × ℝ => a u.1)
        (fun i => (ca i).comp continuous_fst) continuous_snd).2
    have cb : Continuous (fun u : unitInterval × ℝ => b u.1) := by unfold b delay level; fun_prop
    exact (((co c cc).add ((continuous_const.sub cb).mul ((f.cont.comp continuous_snd).sub
      (co (fun _ => p) (fun _ => continuous_const))))).add (cb.mul ((g.cont.comp continuous_snd).sub
      (co (fun _ => q) (fun _ => continuous_const))))).max continuous_const |>.min continuous_const
  have wrap (z) : h z (period n) = h z 0 := by
    unfold h
    rw [(seam S _).2,(seam S p).2,(seam S q).2,f.wraps,g.wraps]
  have small (z x) : h z x ∈ Icc 0 (S/8) :=
    ⟨le_min (le_max_right _ _) (by positivity),min_le_right _ _⟩
  obtain ⟨F,emb,eq⟩ := embed hs (fun z => hr (level S z)) cc ch wrap small
  have flat (z) (hz : level S z ≤ S) : h z = f.value := by
    funext x
    have a : c z = p := left _ hz
    have b₀ : b z = 0 := by unfold b; rw [early hs hz,zero_div]
    simpa only [h,a,b₀,sub_zero,one_mul,zero_mul,add_sub_cancel,add_zero] using clip_eq (f.bounds x)
  have flat' (z) (hz : 4*S ≤ level S z) : h z = g.value := by
    funext x
    have a : c z = q := right _ hz
    have b₁ : b z = 1 := by unfold b; rw [late hz,div_self (by positivity)]
    simpa only [h,a,b₁,sub_self,one_mul,zero_mul,add_zero,add_sub_cancel] using clip_eq (g.bounds x)
  refine ⟨F,⟨emb,?_,?_,?_⟩,?_⟩
  · rintro ⟨x,w,z⟩
    obtain ⟨x,hx,rfl⟩ := rep x
    rw [eq x hx]
    exact ⟨bounds (p := c z) hs x (small z x) w,rfl⟩
  · intro x hx w z hz
    rw [eq x hx,left _ hz,flat _ hz]
  · intro x hx w z hz
    rw [eq x hx,right _ hz,flat' _ hz]
  have mark (i : Fin n) (z : unitInterval) :
      F ((i.val:ℝ),middle,z) = atLevel (Square.marks S (r (level S z)) i) (level S z) := by
    have hx : (i.val:ℝ) ∈ Ico 0 (period n) := ⟨by positivity,
      by exact_mod_cast i.isLt.trans_le (show n ≤ gaps n from le_max_right _ _)⟩
    have lab : h z i.val = (c z i).2 := by
      unfold h
      rw [(label S (c z) i).2,(label S p i).2,(label S q i).2,f.agrees,g.agrees,
        sub_self,sub_self,mul_zero,mul_zero,add_zero,add_zero]
      exact clip_eq ((hr _).bounds i).2
    rw [eq _ hx,band,lab,(label S _ i).1,show depth S middle = 0 by simp [depth,middle],add_zero]
    rfl
  rw [tracks,image_iUnion,prism]
  apply iUnion_congr
  intro i
  ext y
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨level S z,⟨mul_nonneg (by positivity) z.property.1,
      mul_le_of_le_one_right (by positivity) z.property.2⟩,(mark i z).symm⟩
  rintro ⟨t,⟨lo,hi⟩,rfl⟩
  let z : unitInterval := ⟨t/(5*S),div_nonneg lo (by positivity),
    (div_le_one (by positivity)).mpr hi⟩
  have ez : level S z = t := mul_div_cancel₀ _ (by positivity)
  exact ⟨_,⟨z,rfl⟩,by simpa only [ez] using mark i z⟩

/-- The row-break and gap shift, in a physical prism with straight ends.
This theorem includes arbitrary endpoint profiles and empty windows. -/
theorem window (hs : 0 < S) (hp : Rim S 8 p) (hq : Rim S 8 q)
    (f : Profile S p) (g : Profile S q) :
    ∃ F, Product f g F ∧ Pipes (F '' tracks n) := by
  obtain ⟨r,a,b,hr,speed,_⟩ := cyclic_motion hs hp hq
  let R t := r (delay S t)
  have lip (s t : ℝ) : |delay S s - delay S t| ≤ |s-t| := by
    rw [delay,delay]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
    simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (s-S) (t-S) 0
  have vel (s t i) : dist (R s i) (R t i) ≤ 16*|s-t| :=
    (speed _ _ i).trans (mul_le_mul_of_nonneg_left (lip s t) (by norm_num))
  have cont (i) : Continuous (fun t => R t i) := by
    refine (show LipschitzWith 16 (fun t => R t i) from LipschitzWith.of_dist_le_mul ?_).continuous
    intro s t
    simpa only [NNReal.coe_ofNat,Real.dist_eq s t] using vel s t i
  obtain ⟨F,H,h⟩ := thicken hs f g (fun t => hr (delay S t)) cont
    (fun t ht => by rw [early hs ht,a]) (fun t ht => by rw [late ht,b])
  exact ⟨F,H,h.symm ▸ Square.pipes hs _ (fun t => hr (delay S t)) vel⟩

#print axioms embed
#print axioms thicken
#print axioms window

end Diao.Belt
end
