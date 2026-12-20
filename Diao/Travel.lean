module

public import Diao.Dilate

/-!
The motion in a length `6*S` prism, before the two straight end collars.
The lifting coordinate is always measured on the *larger* square. The
first component of a frame converts this to the true transverse scale.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao.Belt

abbrev Frame (n : ℕ) := ℝ × (Fin n → ℝ × ℝ)

variable {n : ℕ} {S d e a b s t : ℝ} {x y z : Frame n}

def physical (S : ℝ) (x : Frame n) (i : Fin n) := x.1 • Square.marks S x.2 i

def Ready (S : ℝ) (x : Frame n) :=
  x.1 ∈ Ioc 0 1 ∧ Rim S 0 x.2 ∧ ∀ i j, i ≠ j → 1/2 ≤ dist (physical S x i) (physical S x j)

def Travel (S d : ℝ) (x y : Frame n) :=
  0 < d ∧ ∃ r : ℝ → Frame n, Continuous r ∧ (∀ u ≤ 0, r u = x) ∧ (∀ u ≥ d, r u = y) ∧
    (∀ u, Ready S (r u)) ∧ ∀ u v i, dist (physical S (r u) i) (physical S (r v) i) ≤ 64*|u-v|

namespace Travel

private lemma make (hd : 0 < d) (r : ℝ → Frame n) (cr : Continuous r) (l : r 0 = x) (h : r d = y)
    (good : ∀ u ∈ Icc 0 d, Ready S (r u))
    (speed : ∀ u ∈ Icc 0 d, ∀ v ∈ Icc 0 d, ∀ i,
      dist (physical S (r u) i) (physical S (r v) i) ≤ 64*|u-v|) :
    Travel S d x y := by
  let f (u : ℝ) := min (max u 0) d
  have mem (u) : f u ∈ Icc 0 d := ⟨le_min (le_max_right _ _) hd.le,min_le_right _ _⟩
  refine ⟨hd,r ∘ f,cr.comp (by unfold f; fun_prop),fun u hu => ?_,fun u hu => ?_,fun u =>
    good _ (mem u),fun u v i => ?_⟩
  · simp only [comp_apply,f,max_eq_right hu,min_eq_left hd.le,l]
  · simp only [comp_apply,f,min_eq_right (hu.trans (le_max_left _ _)),h]
  have b : |f u - f v| ≤ |u-v| := (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (by simpa using abs_max_sub_max_le_max u 0 v 0) (by simp))
  exact (speed _ (mem u) _ (mem v) i).trans (by gcongr)

lemma reverse (h : Travel S d x y) : Travel S d y x := by
  obtain ⟨hd,r,cr,l,k,g,v⟩ := h
  refine ⟨hd,fun t => r (d-t),cr.comp (by fun_prop),fun t ht => k _ (by linarith),
    fun t ht => l _ (by linarith),fun _ => g _,?_⟩
  intro u w i
  simpa only [sub_sub_sub_cancel_left,abs_sub_comm w u] using v (d-u) (d-w) i

lemma append (h : Travel S d x y) (k : Travel S e y z) : Travel S (d+e) x z := by
  obtain ⟨hd,r,cr,l,m,g,v⟩ := h
  obtain ⟨he,p,cp,m',b,g',v'⟩ := k
  let f := fun u => if u ≤ d then r u else p (u-d)
  have eq : r d = p (d-d) := (m d le_rfl).trans (m' _ (by linarith)).symm
  have left {u} (hu : u ≤ d) : f u = r u := ite_eq_left hu
  have right {u} (hu : d ≤ u) : f u = p (u-d) := by
    rcases hu.eq_or_lt with rfl|lt
    · exact (left le_rfl).trans eq
    exact ite_eq_right lt.not_ge
  have cf : Continuous f := cr.if_le (cp.comp (continuous_id.sub continuous_const))
    continuous_id continuous_const (fun u hu => by change u = d at hu; subst u; exact eq)
  refine ⟨by positivity,f,cf,fun u hu => (left (by linarith)).trans (l _ hu),
    fun u hu => (right (by linarith)).trans (b _ (by linarith)),?_,?_⟩
  · intro u; unfold f; split; exact g _; exact g' _
  intro u w i
  wlog le : u ≤ w generalizing u w
  · rw [dist_comm,abs_sub_comm]; exact this w u (le_of_not_ge le)
  rcases le_total w d with hw|hw
  · rw [left (le.trans hw),left hw]; exact v _ _ _
  rcases le_total d u with hu|hu
  · rw [right hu,right hw]
    simpa only [sub_sub_sub_cancel_right] using v' (u-d) (w-d) i
  rw [left hu,right hw]
  refine (dist_triangle _ (physical S (r d) i) _).trans ?_
  have hi := v' (d-d) (w-d) i
  rw [← eq,sub_sub_sub_cancel_right] at hi
  refine (add_le_add (v _ _ i) hi).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonpos (sub_nonpos.mpr hw),
    abs_of_nonpos (sub_nonpos.mpr le)]
  linarith

private lemma still (hs : 0 < S) {p : Fin n → ℝ × ℝ} (hp : Rim S 0 p) (i) :
    |(p i).2| ≤ S/4 ∧ ‖Square.marks S p i‖ ≤ 2*S := by
  have h := (hp.bounds i).2
  have size : |(p i).2| ≤ S/4 := (abs_of_nonneg h.1).trans_le (by linarith [h.2])
  exact ⟨size,by rw [Square.marks,Square.radius hs size]; linarith [h.2]⟩

lemma cyclic (hs : 0 < S) {p q : Fin n → ℝ × ℝ} (hp : Rim S 8 p) (hq : Rim S 8 q) :
    Travel S (3*S) (1,p) (1,q) := by
  obtain ⟨r,l,h,hr,speed,_⟩ := cyclic_motion hs hp hq
  have cr : Continuous r := by
    refine continuous_pi fun i => (show LipschitzWith 16 (fun t => r t i) from
      LipschitzWith.of_dist_le_mul ?_).continuous
    intro u v
    simpa only [NNReal.coe_ofNat,Real.dist_eq u v] using speed u v i
  refine make (by positivity) (fun t => (1,r t)) (continuous_const.prodMk cr)
    (by rw [l]) (by rw [h]) ?_ ?_
  · intro t _
    refine ⟨⟨zero_lt_one,le_rfl⟩,(hr t).weaken (by norm_num),?_⟩
    intro i j ne
    have g := hr t
    obtain ⟨k,hk⟩ := Square.inverse hs (g.bounds i).2 (g.bounds j).2 (r t i).1 (r t j).1
    simp only [physical,one_smul,Square.marks]
    linarith only [(g.separated hs i j ne k).trans hk]
  intro u _ v _ i
  simp only [physical,one_smul,Square.marks]
  have le := (still hs ((hr u).weaken (by norm_num)) i).1
  apply (Square.upper hs le _ _ _).trans
  linarith only [speed u v i]

lemma grow (hs : 0 < s) (ha : 1 ≤ a) {p : Fin n → ℝ × ℝ} (hp : Rim s 0 p)
    (sep : ∀ i j, i ≠ j → 1/2 ≤ dist (Square.marks s p i) (Square.marks s p j)) :
    Travel (a*s) (a*s) (a⁻¹,a • p) (1,a • p) := by
  have pa := zero_lt_one.trans_le ha
  have small := inv_le_one_of_one_le₀ ha
  let f := fun t => a⁻¹ + (1-a⁻¹)*(t/(a*s))
  refine make (by positivity) (fun t => (f t,a • p)) (by unfold f; fun_prop)
    (by simp [f]) (by simp [f,div_self (by positivity : a*s ≠ 0)]) ?_ ?_
  · intro t ht
    have g : a⁻¹ ≤ f t := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr small)
      (div_nonneg ht.1 (by positivity)))
    have pos := (inv_pos.mpr pa).trans_le g
    have hi := mul_le_of_le_one_right (sub_nonneg.mpr small) ((div_le_one (by positivity :
      0 < a*s)).mpr ht.2)
    refine ⟨⟨pos,by dsimp only [f]; linarith⟩,hp.enlarge ha,?_⟩
    intro i j ne
    simp only [physical,Square.marks_scale pa,dist_smul₀,Real.norm_eq_abs,abs_of_pos pos,
      abs_of_pos pa,← mul_assoc]
    exact (sep i j ne).trans (le_mul_of_one_le_left dist_nonneg (by
      simpa only [inv_mul_cancel₀ pa.ne'] using mul_le_mul_of_nonneg_right g pa.le))
  intro u _ v _ i
  have e : |f u-f v| ≤ |u-v|/(a*s) := by
    rw [show f u-f v = (1-a⁻¹)*((u-v)/(a*s)) by unfold f; ring,abs_mul,abs_div,
      abs_of_nonneg (sub_nonneg.mpr small),abs_of_pos (by positivity : 0 < a*s)]
    exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
  simp only [physical,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul e (still (by positivity) (hp.enlarge ha) i).2 (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_left_comm,div_mul_cancel₀ _ (by positivity)]
  linarith [abs_nonneg (u-v)]

lemma flip (hs : 0 < s) (ha : 1 ≤ a) {b : Fin n → Bead} (h : Rows s b) :
    Travel (a*s) (a*s/2) (1,a • Rows.read b 0) (1,a • Rows.read b 1) := by
  have pa := zero_lt_one.trans_le ha
  let f (u : ℝ) := u/(a*s/2)
  let p (u : ℝ) := a • Rows.read b (f u)
  have cp : Continuous p := by
    refine continuous_pi fun i => ?_
    have c : Continuous ((b i).atTime) := by
      refine (show LipschitzWith ⟨s/4,by positivity⟩ (b i).atTime from
        LipschitzWith.of_dist_le_mul ?_).continuous
      intro u v; rw [Real.dist_eq]; exact Bead.speed (h.valid i) _ _
    exact (c.comp (show Continuous f by unfold f; fun_prop)).const_smul a
  have mem {t} (ht : t ∈ Icc 0 (a*s/2)) : f t ∈ Icc 0 1 :=
    ⟨div_nonneg ht.1 (by positivity),(div_le_one (by positivity)).mpr ht.2⟩
  have positive : 0 < a*s/2 := by positivity
  refine make positive (fun t => (1,p t)) (continuous_const.prodMk cp)
    (by simp [p,f]) (by simp [p,f,div_self positive.ne']) ?_ ?_
  · intro u hu
    refine ⟨⟨zero_lt_one,le_rfl⟩,(h.order (mem hu)).enlarge ha,?_⟩
    intro i j ne
    simp only [physical,p,one_smul,Square.marks_scale pa,dist_smul₀,Real.norm_eq_abs,abs_of_pos pa]
    exact (h.separated hs (mem hu) i j ne).trans (le_mul_of_one_le_left dist_nonneg ha)
  intro u hu v _ i
  simp only [physical,p,one_smul,Square.marks_scale pa,dist_smul₀,Real.norm_eq_abs,abs_of_pos pa]
  have k := Bead.speed (h.valid i) (f u) (f v)
  have raw : dist (Square.marks s (Rows.read b (f u)) i) (Square.marks s (Rows.read b (f v)) i) ≤
      4*dist ((b i).atTime (f u)) ((b i).atTime (f v)) :=
    Square.upper hs (still hs (h.order (mem hu)) i).1 _ _ _
  apply (mul_le_mul_of_nonneg_left raw pa.le).trans
  rw [show f u-f v = (u-v)/(a*s/2) by unfold f; ring,abs_div,abs_of_pos positive] at k
  have le : a * (4*(s/4*(|u-v|/(a*s/2)))) = 2*|u-v| := by field_simp
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (by norm_num)) pa.le).trans
    (le.trans_le (by linarith [abs_nonneg (u-v)]))

theorem prepare (hs : 0 < s) (ha : 1 ≤ a) (eq : a*s = S) {p : Fin n → Bead} (h : Rows s p) :
    Travel S (S+S/2) (a⁻¹,a • Rows.read p 1) (1,a • Rows.read p 0) ∧
      Rim S 8 (a • Rows.read p 0) := by
  subst S
  have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  exact ⟨(grow hs ha (h.order ht) (h.separated hs ht)).append (flip hs ha h).reverse,
    h.rising.enlarge ha⟩

theorem between (hs : 0 < s) (ht : 0 < t) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (l : a*s = S) (r : b*t = S) {p q : Fin n → Bead} (hp : Rows s p) (hq : Rows t q) :
    Travel S (6*S) (a⁻¹,a • Rows.read p 1) (b⁻¹,b • Rows.read q 1) := by
  obtain ⟨f,hf⟩ := prepare hs ha l hp
  obtain ⟨g,hg⟩ := prepare ht hb r hq
  have pos : 0 < S := by rw [← l]; positivity
  rw [show 6*S = S+S/2 + 3*S + (S+S/2) by ring]
  exact (f.append (cyclic pos hf hg)).append g.reverse

end Travel

#print axioms Travel.between

end Diao.Belt
end
