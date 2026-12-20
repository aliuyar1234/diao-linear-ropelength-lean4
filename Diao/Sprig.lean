module

public import Diao.Spokes

/-!
There are only finitely many model strands, irrespective of the disk
chart. A pair of half-edges at the centre may meet. Half-edges belonging
to different sheets at a double point have different heights there.
-/

@[expose] public section

open Function Topology
open Set hiding center

noncomputable section
namespace Diao.Bowl

open Rack Stamp

def crest : Option Bool → ℝ
  | none => 0
  | some true => 1/4
  | some false => -1/4

def taper (b : Option Bool) (t : ℝ) : Depth := ⟨crest b * (1-shade t),by
  have k : shade t ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  rcases b with _|(_|_) <;> simp only [mem_Icc,crest] <;> constructor <;> linarith [k.1,k.2]⟩

@[fun_prop] lemma cont_taper (b) : Continuous (taper b) := by
  unfold taper shade; fun_prop

theorem taper_back (b) {t} (h : t ≤ 2) : (taper b t : ℝ) = crest b := by
  simp [taper,shade,max_eq_left (sub_nonpos.mpr h)]

theorem taper_end (b) {t} (h : 3 ≤ t) : taper b t = center := by
  apply Subtype.ext
  simp [taper,shade,center,min_eq_left (show 1 ≤ max 0 (t-2) from
    le_trans (by linarith : (1:ℝ) ≤ t-2) (le_max_right _ _))]

variable {n : ℕ}

def strand (i : Fin n) (b : Option Bool) (t : ℝ) := draw (label i) t (taper b t)

private theorem early (i : Fin n) (b) {t} (h : t ≤ 2) :
    strand i b t = !₂[(max t 1-2)*(2+crest b)-2,min t 1*seat i,min t 1*(width n+crest b)] := by
  rw [strand,draw,axis_back h,cross_back h,bare_mark]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,taper_back b h]

private theorem late (i : Fin n) (b) {t} (h : 2 ≤ t) :
    strand i b t = !₂[t-4,seat i,width n+crest b+shade t*(Slot.z (dim n) i-crest b)] := by
  have k : 1 ≤ width n + taper b t := by linarith [large n,(taper b t).property.1]
  have tooth : Slot.comb (dim n) (seat i) = Slot.z (dim n) i :=
    Slot.marked (pos n) (i.isLt.trans_le (pop n))
  rw [strand,draw,axis_front h,cross_front h,bare_mark]
  simp only [brush,tooth,max_eq_right (zero_le_one.trans k),min_eq_left k,mul_one]
  rw [show (taper b t : ℝ) = crest b*(1-shade t) from rfl]
  ext j; fin_cases j <;> simp; ring

private theorem broken (i : Fin n) (b) : Broken (strand i b) := by
  constructor
  · refine ⟨!₂[0,seat i,width n+crest b],fun s hs t ht => ?_⟩
    rw [early i b (by linarith [ht.2] : t ≤ 2),early i b (by linarith [hs.2] : s ≤ 2),
      max_eq_right ht.2,max_eq_right hs.2,min_eq_left ht.2,min_eq_left hs.2]
    ext k; fin_cases k <;> simp <;> ring
  · refine ⟨!₂[2+crest b,0,0],fun s hs t ht => ?_⟩
    rw [early i b ht.2,early i b hs.2,max_eq_left ht.1,max_eq_left hs.1,
      min_eq_right ht.1,min_eq_right hs.1]
    ext k; fin_cases k <;> simp; ring
  · refine ⟨!₂[1,0,Slot.z (dim n) i-crest b],fun s hs t ht => ?_⟩
    have mid (u : ℝ) (hu : u ∈ Icc (2:ℝ) 3) : shade u = u-2 := by
      rw [shade,max_eq_right (sub_nonneg.mpr hu.1),min_eq_right (by linarith [hu.2])]
    rw [late i b ht.1,late i b hs.1,mid t ht,mid s hs]
    ext k; fin_cases k <;> simp; ring
  refine ⟨!₂[1,0,0],fun s hs t ht => ?_⟩
  rw [strand,strand,collar ht.1,collar hs.1,taper_end b ht.1,taper_end b hs.1]
  ext k; fin_cases k <;> simp

def Pairs (σ : Fin n → Option Bool) := ∀ i, ∃ j, ∀ k, σ i = σ k → k = i ∨ k = j

def paths (σ : Fin n → Option Bool) := unionPaths (fun i => strand i (σ i))

theorem templates (σ : Fin n → Option Bool) (h : Pairs σ) :
    IsCompact (paths σ) ∧ Corners (paths σ) := by
  have c (i : Fin n) : Continuous (fun t : Radius => strand i (σ i) t) :=
    continuous_mold.comp ((continuous_const.prodMk continuous_id).prodMk
      ((cont_taper _).comp continuous_subtypeVal))
  refine ⟨compact_paths _ c,corners _ c (fun i => broken _ _) ?_ ?_⟩
  · intro i j s t eq
    obtain ⟨e,_,zero|same⟩ := (identify s.property.1 t.property.1).mp eq
    · exact ⟨Subtype.ext e,.inl zero⟩
    have k := congrArg (fun x => bare (x,center)) same
    rw [bare_mark,bare_mark] at k
    exact ⟨Subtype.ext e,.inr (seat_inj (Prod.mk.inj k).1)⟩
  intro i
  obtain ⟨j,p⟩ := h i
  refine ⟨j,fun k e => p k ?_⟩
  have u := congrArg Subtype.val ((identify le_rfl le_rfl).mp e).2.1
  rw [taper_back _ (by norm_num),taper_back _ (by norm_num)] at u
  revert u
  rcases σ i with _|(_|_) <;> rcases σ k with _|(_|_) <;> norm_num [crest]

theorem common : ∃ δ ∈ Ioc (0:ℝ) (1/130), ∀ n ≤ 4, ∀ σ : Fin n → Option Bool,
    Pairs σ → ∀ F : Motion, Secants (F '' paths σ) δ δ := by
  let I := Σ n : Fin 5, {σ : Fin n → Option Bool // Pairs σ}
  obtain ⟨δ,p,h,good⟩ := uniform_templates (ι := I) (K := fun i => paths i.2.val)
    (fun i => (templates _ i.2.property).1) (fun i => (templates _ i.2.property).2)
  exact ⟨δ,⟨p,h⟩,fun n hn σ pair => good ⟨⟨n,Nat.lt_succ_of_le hn⟩,σ,pair⟩⟩

#print axioms templates
#print axioms common

end Diao.Bowl
end
