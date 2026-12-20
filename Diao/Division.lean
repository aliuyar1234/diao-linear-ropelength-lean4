module

public import Diao.Circuit

/-! Consecutive gaps on a parameter circle, including the gap ending
at the chosen origin. The complement of a closed gap is connected and
contains another spoke when there are at least three. -/

@[expose] public section

open Function Set Topology

noncomputable section
namespace Diao.Paint
open Plot (Phase)

lemma lift_in (z : Phase) (a : ℝ) : ∃ y ∈ Ico a (a+1), (y : Phase) = z := by
  obtain ⟨y,⟨l,r⟩,e⟩ := AddCircle.eq_coe_Ico (z-(a : Phase))
  exact ⟨a+y,⟨by linarith,by linarith⟩,by rw [AddCircle.coe_add,e]; abel⟩

def arc (a b : ℝ) := (fun x : ℝ => (x : Phase)) '' Icc a b

lemma arc_out {a b : ℝ} (lt : a < b) : IsPreconnected (arc a b)ᶜ := by
  have eq : (arc a b)ᶜ = (fun x : ℝ => (x : Phase)) '' Ioo b (a+1) := by
    refine subset_antisymm ?_ ?_
    · intro z n
      obtain ⟨y,m,rfl⟩ := lift_in z a
      exact ⟨y,⟨lt_of_not_ge (fun h => n ⟨_,⟨m.1,h⟩,rfl⟩),m.2⟩,rfl⟩
    rintro _ ⟨t,⟨l,r⟩,rfl⟩ ⟨s,⟨k,w⟩,eq⟩
    exact (w.trans_lt l).ne (AddCircle.injOn_coe_Ico 1 a ⟨k,(w.trans_lt l).trans r⟩
      ⟨(lt.trans l).le,r⟩ eq)
  rw [eq]; exact isPreconnected_Ioo.image _ (AddCircle.continuous_mk' _).continuousOn

structure Division (Z : Set Phase) where
  Index : Type
  fin : Finite Index
  a : Index → ℝ
  b : Index → ℝ
  lt : ∀ i, a i < b i
  span : ∀ i, b i < a i + 1
  cover : ∀ z, ∃ i, z ∈ arc (a i) (b i)
  ends : ∀ i x, x ∈ Icc (a i) (b i) → ((x : Phase) ∈ Z ↔ x = a i ∨ x = b i)
  unique : ∀ i j z, z ∈ arc (a i) (b i) → z ∈ arc (a j) (b j) → z ∉ Z → i = j
  spare : ∀ i, ∃ z ∈ Z, z ∉ arc (a i) (b i)

namespace Division
variable {Z : Set Phase}

private lemma misses (many : 3 ≤ Z.ncard) (a b : ℝ)
    (h : ∀ x ∈ Icc a b, (x : Phase) ∈ Z ↔ x = a ∨ x = b) : ∃ z ∈ Z, z ∉ arc a b := by
  by_contra! no
  have sub : Z ⊆ {(a : Phase),(b : Phase)} := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := no z hz
    rcases (h x hx).mp hz with rfl|rfl <;> simp
  have r := many.trans ((ncard_le_ncard sub).trans (ncard_insert_le _ _))
  simp at r

theorem exists_for (fin : Z.Finite) (many : 3 ≤ Z.ncard) : Nonempty (Division Z) := by
  obtain ⟨w,m⟩ := (ncard_pos fin).mp (by omega)
  obtain ⟨r,_,rfl⟩ := AddCircle.eq_coe_Ico w
  let f (t : ℝ) := r + (t+1)/2
  have mono : StrictMono f := by intro a b h; unfold f; linarith
  have start : f (-1) = r := by simp [f]
  have stop : f 1 = r + 1 := by norm_num [f]
  have select (z : Phase) : ∃ t ∈ Ico (-1:ℝ) 1, (f t : Phase) = z := by
    obtain ⟨x,⟨l,u⟩,rfl⟩ := lift_in z r
    exact ⟨2*(x-r)-1,⟨by linarith,by linarith⟩,congrArg (fun a : ℝ => (a : Phase)) (by dsimp [f]; ring)⟩
  let T := {t ∈ Icc (-1:ℝ) 1 | (f t : Phase) ∈ Z}
  have top : (1:ℝ) ∈ T := ⟨right_mem_Icc.mpr (by norm_num),by rw [stop,AddCircle.coe_add_period]; exact m⟩
  have finite : T.Finite := by
    rw [← insert_sdiff_self_of_mem top]
    refine (fin.of_injOn (s := T \ {1}) (f := fun t => (f t : Phase)) (fun _ h => h.1.2) ?_).insert _
    have in_range {t} (v : t ∈ T \ {1}) : f t ∈ Ico r (r+1) :=
      ⟨start ▸ mono.monotone v.1.1.1,stop ▸ mono (v.1.1.2.lt_of_ne v.2)⟩
    exact fun _ h _ k e => mono.injective (AddCircle.injOn_coe_Ico _ r (in_range h) (in_range k) e)
  let d : Wedge.Nodes := ⟨T,finite,⟨left_mem_Icc.mpr (by norm_num),by rw [start]; exact m⟩,top,
    fun _ h => h.1⟩
  let a (i : d.gap) := f i.val.1.val
  let b (i : d.gap) := f i.val.2.val
  have lo (i) : r ≤ a i := start ▸ mono.monotone (d.sub i.val.1.property).1
  have hi (i) : b i ≤ r+1 := stop ▸ mono.monotone (d.sub i.val.2.property).2
  have lt (i) : a i < b i := mono i.property.1
  have ends (i) (x) (hx : x ∈ Icc (a i) (b i)) : (x : Phase) ∈ Z ↔ x = a i ∨ x = b i := by
    refine ⟨fun h => ?_,?_⟩
    · let t := 2*(x-r)-1
      have ft : f t = x := by unfold f t; ring
      have m : t ∈ d.T := ⟨⟨by unfold t; linarith [lo i,hx.1],by unfold t; linarith [hi i,hx.2]⟩,
        ft.symm ▸ h⟩
      exact (i.property.2 _ m).imp
        (fun k => hx.1.antisymm' (ft ▸ mono.monotone k)) (fun k => hx.2.antisymm (ft ▸ mono.monotone k))
    rintro (rfl|rfl)
    · exact i.val.1.property.2
    exact i.val.2.property.2
  have spare (i) := misses many (a i) (b i) (ends i)
  have finiteGap : Finite d.gap := by let _ := d.fin.to_subtype; unfold Wedge.Nodes.gap; infer_instance
  refine ⟨d.gap,finiteGap,a,b,lt,?_,?_,ends,?_,spare⟩
  · intro i
    obtain ⟨z,_,hz⟩ := spare i
    obtain ⟨x,l,rfl⟩ := lift_in z (a i)
    exact lt_of_not_ge fun k => hz ⟨_,⟨l.1,l.2.le.trans k⟩,rfl⟩
  · intro z
    obtain ⟨x,k,rfl⟩ := select z
    obtain ⟨i,l⟩ := d.locate (Ico_subset_Icc_self k)
    exact ⟨i,_,⟨mono.monotone l.1,mono.monotone l.2⟩,rfl⟩
  rintro i j z ⟨x,l,rfl⟩ ⟨y,k,e⟩ n
  change (y : Phase) = (x : Phase) at e
  have inner (i : d.gap) (u) (m : u ∈ Icc (a i) (b i)) (h : (u : Phase) ∉ Z) : u ∈ Ioo (a i) (b i) := by
    have f := mt (ends i u m).mpr h
    exact ⟨m.1.lt_of_ne (fun e => f (.inl e.symm)),m.2.lt_of_ne (fun e => f (.inr e))⟩
  obtain ⟨il,ir⟩ := inner _ _ l n
  obtain ⟨jl,jr⟩ := inner _ _ k (e.symm ▸ n)
  obtain rfl : y = x := AddCircle.injOn_coe_Ico 1 r ⟨(lo j).trans k.1,jr.trans_le (hi j)⟩
    ⟨(lo i).trans l.1,ir.trans_le (hi i)⟩ e
  have left := mono.lt_iff_lt.mp (il.trans jr)
  have right := mono.lt_iff_lt.mp (jl.trans ir)
  apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
  · exact le_antisymm ((j.property.2 _ i.val.1.property).resolve_right left.not_ge)
      ((i.property.2 _ j.val.1.property).resolve_right right.not_ge)
  exact le_antisymm ((i.property.2 _ j.val.2.property).resolve_left left.not_ge)
    ((j.property.2 _ i.val.2.property).resolve_left right.not_ge)

#print axioms exists_for

end Division
end Diao.Paint
end
