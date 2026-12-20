module

public import Diao.Court

/-!
The same three projection tests cover the incoming rows and the upward
row. For the carriers we only use the location of the section. For the
strands we use straightness for one unit and spacing of the marks.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Gate

def Outside (D w : ℝ) (g : Gate) (A : Set Space) :=
  ∀ x ∈ A, ∃ q t, lane (D/2) g q ∧ 0 ≤ t ∧ x = put D w g q t

def Straight (D w : ℝ) (g : Gate) (A : Set Space) :=
  ∀ q t, t < 1 → put D w g q t ∈ A → put D w g q 0 ∈ A

def Spaced (A : Set (ℝ × ℝ)) := ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1/2 ≤ dist p q

variable {D w : ℝ} {A B : Set Space} {g h : Gate}

lemma lane.loosen {q} (l : lane (D/2) g q) (hd : 0 ≤ D) : lane D g q :=
  fun eq => by linarith [l eq]

lemma Outside.mono (a : Outside D w g A) (h : B ⊆ A) : Outside D w g B :=
  fun x hx => a x (h hx)

theorem Outside.gap (a : Outside D w g A) (b : Outside D w h B) (hd : 4 ≤ D) (ne : g ≠ h) :
    ∀ x ∈ A, ∀ y ∈ B, 1 ≤ dist x y := by
  intro x hx y hy
  obtain ⟨p,s,l,u,rfl⟩ := a x hx
  obtain ⟨q,t,r,v,rfl⟩ := b y hy
  exact distinct hd ne (l.loosen (by linarith)) (r.loosen (by linarith)) u v

theorem contact (hd : 4 ≤ D) (a : A ⊆ court D w) (b : Outside D w g B) :
    A ∩ B = (fun p => put D w g p 0) '' (lip D w g A ∩ lip D w g B) := by
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨q,t,l,v,rfl⟩ := b x hy
    obtain ⟨p,h⟩ := facing (s := t) hd l (a hx) (by simp)
    obtain rfl := h.antisymm v
    exact ⟨q,⟨⟨p,hx⟩,p,hy⟩,rfl⟩
  rintro ⟨p,⟨⟨_,hx⟩,_,hy⟩,rfl⟩; exact ⟨hx,hy⟩

lemma represent (D w : ℝ) (g : Gate) (x : Space) : ∃ p t, x = put D w g p t := by
  obtain ⟨y,rfl⟩ := (frame D w g).surjective x
  exact ⟨_,_,congrArg _ (from_level y).symm⟩

theorem junction (hd : 4 ≤ D) (a : A ⊆ court D w) (b : Outside D w g B)
    (ca : Collared D w A) (cb : Straight D w g B)
    (fit : lip D w g A = lip D w g B) (spaced : Spaced (lip D w g B)) :
    ∃ m v, Seam A B m v (1/130) := by
  let F := frame D w g
  let m := (fun q => put D w g q 0) '' lip D w g B
  let v := fun _ : Space => F.linearIsometryEquiv (EuclideanSpace.single 2 1)
  have pass (x) (hx : x ∈ A) (y) (hy : y ∈ B) (near : dist x y < 2*(1/130)) :
      (∃ p ∈ m, x ∈ LineThrough p (v p) ∧ dist x p ≤ dist x y) ∧
      (∃ p ∈ m, y ∈ LineThrough p (v p) ∧ dist y p ≤ dist x y) := by
    obtain ⟨q,s,l,lo,rfl⟩ := b y hy
    obtain ⟨p,t,rfl⟩ := represent D w g x
    obtain ⟨r,hi⟩ := facing hd l (a hx) (by linarith)
    have bound : |t-s| ≤ dist (put D w g p t) (put D w g q s) := by
      rw [put,put,AffineIsometryEquiv.dist_map]; exact (le_max_right _ _).trans (level_lower _ _ _ _)
    rw [abs_of_nonpos (by linarith : t-s ≤ 0)] at bound
    have mp : p ∈ lip D w g B := fit ▸ (show p ∈ lip D w g A from ⟨r,ca g p t r (by linarith) hi hx⟩)
    have mq : q ∈ lip D w g B := ⟨l.loosen (by linarith),cb q s (by linarith) hy⟩
    exact ⟨⟨_,mem_image_of_mem _ mp,(parallel F p t).1,(parallel F p t).2.trans_le
      (by rw [abs_of_nonpos hi]; linarith)⟩,⟨_,mem_image_of_mem _ mq,(parallel F q s).1,
      (parallel F q s).2.trans_le (by rw [abs_of_nonneg lo]; linarith)⟩⟩
  refine ⟨m,v,fun _ _ => ?_,?_,fun x hx y hy lt => (pass _ hx _ hy lt).1,?_⟩
  · simp [v,EuclideanSpace.single,PiLp.norm_single]
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    change _ ≤ dist (F (atLevel p 0)) (F (atLevel q 0))
    rw [F.dist_map]
    exact le_trans (by norm_num : 4*(1/130:ℝ) ≤ 1/2) ((spaced p hp q hq
      (fun e => ne (by rw [e]))).trans ((le_max_left _ _).trans (level_lower _ _ _ _)))
  intro y hy x hx lt
  rw [dist_comm] at lt ⊢
  exact (pass _ hx _ hy lt).2

theorem three (hd : 4 ≤ D) (a : A ⊆ court D w) (ca : Collared D w A) (pa : Pipes A)
    {B : Gate → Set Space} (b : ∀ g, Outside D w g (B g))
    (cb : ∀ g, Straight D w g (B g)) (pb : ∀ g, Pipes (B g))
    (fit : ∀ g, lip D w g A = lip D w g (B g)) (spaced : ∀ g, Spaced (lip D w g (B g))) :
    Pipes (A ∪ ⋃ g, B g) :=
  pa.attach B pb (fun g => junction hd a (b g) ca (cb g) (fit g) (spaced g))
    (fun i j ne => (b i).gap (b j) hd ne)

#print axioms contact
#print axioms junction
#print axioms three

end Diao.Gate
end
