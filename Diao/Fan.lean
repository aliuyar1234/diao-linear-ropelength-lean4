module

public import Diao.Docks

/-!
Mount every end and top converter at once. The near test only uses the
flat carrier in the coordinates of its own socket. The number of split
intervals does not enter the estimates.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao

variable {R k : ℕ} {D : ℝ} {B : Rack R k D} {P : Ledger R k}

namespace Rack

variable (B P)

theorem straight_back (a : P.Socket) (x : Space) (hx : x ∈ B.warp '' B.skeleton P)
    (y : Space) (hy : y ∈ B.reach P a) (near : dist x y < 1) :
    ∃ i t, t ≤ 0 ∧ x = B.frame P a (atLevel ((B.mouth P a).points i) t) := by
  obtain ⟨bound,_,_,high⟩ := B.box P (B.thin center) (B.contains P hx)
  cases a with
  | inl b =>
    obtain ⟨t,⟨lo,_⟩,e,_⟩ := B.reach_side P hy
    have d := coord_close near 0
    rw [e] at d
    have h : 2*L R ≤ signed b (x 0) ∧ signed b (x 0) ≤ D := by
      cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,abs_lt] at d ⊢ <;>
        constructor <;> linarith [B.room,B.scale.1,le_abs_self (x 0),neg_le_abs (x 0)]
    have same : signed b (signed b (x 0)) = x 0 := by cases b <;> simp [signed]
    obtain ⟨i,eq⟩ := (B.end_tracks P b h.1 h.2).subset ⟨hx,same.symm⟩
    refine ⟨i,signed b (x 0)-D,sub_nonpos.mpr h.2,?_⟩
    rw [B.side_frame,add_sub_cancel]; exact eq.symm
  | inr j =>
    obtain ⟨⟨lo,_⟩,_,w⟩ := B.reach_top P hy
    have l : L R ≤ x 2 := by linarith [B.scale.1,coord_close near 2,neg_le_abs (x 2-y 2)]
    have zone : |x 1-B.site j| ≤ 3*L R := by
      linarith only [abs_sub_le (x 1) (y 1) (B.site j),coord_close near 1,w,B.scale.1]
    obtain ⟨i,eq⟩ := (B.top_tracks P j j.property l high).subset ⟨hx,rfl,zone⟩
    refine ⟨i,x 2-100*L R,sub_nonpos.mpr high,?_⟩
    rw [B.top_frame,add_sub_cancel]; exact eq.symm

theorem faces_marked (a : P.Socket) (i : Fin (P.count a)) :
    B.frame P a (atLevel ((B.mouth P a).points i) 0) ∈ B.warp '' B.skeleton P := by
  cases a with
  | inl b =>
    rw [B.side_frame,add_zero]
    have w : 2*L R ≤ D := by linarith [B.size,B.room]
    exact ((B.end_tracks P b w le_rfl).symm.subset (mem_range_self i)).1
  | inr j =>
    rw [B.top_frame,add_zero]
    have w : L R ≤ 100*L R := by linarith [B.size]
    exact ((B.top_tracks P j j.property w le_rfl).symm.subset (mem_range_self i)).1

end Rack

structure Fan (B : Rack R k D) (P : Ledger R k) (V : ∀ a, Window (P.count a)) where
  tube : ∀ a, Sleeve (B.mouth P a).S (B.mouth P a) (V a)

namespace Fan

open Rack

variable {V : ∀ a, Window (P.count a)} (T : Fan B P V)

theorem exists_of_size (fits : ∀ a, (V a).S ≤ (B.mouth P a).S) : Nonempty (Fan B P V) :=
  ⟨⟨fun a => (Sleeve.exists_of_size le_rfl (fits a)).some⟩⟩

def arm (a : P.Socket) := (T.tube a).mount (B.frame P a)

theorem arm_embedded (a) : IsClosedEmbedding (T.arm a) := (T.tube a).embedded_mount _

theorem arm_reach (a) : range (T.arm a) ⊆ B.reach P a := by
  rintro _ ⟨p,rfl⟩
  let x := (T.tube a).route p
  exact ⟨(x 0,x 1),x 2,((T.tube a).size p).1,((T.tube a).bound (B.mouth P a).face.pos p).1,
    congrArg (B.frame P a) (from_level x).symm⟩

lemma arm_gap (a b : P.Socket) (h : a ≠ b) (x y) : 1 ≤ dist (T.arm a x) (T.arm b y) :=
  B.reach_gap P a b h _ (T.arm_reach a (mem_range_self x)) _ (T.arm_reach b (mem_range_self y))

theorem on_seat (a : P.Socket) (u : Depth) :
    range (fun x => T.arm a (x,u,0)) = B.relief P u ∩ B.seat P a :=
  ((T.tube a).contact _ u).trans (B.seat_eq P a u)

theorem outer (a : P.Socket) (u : Depth) :
    range (fun x => T.arm a (x,u,1)) = (fun q => B.frame P a (atLevel q (10*(B.mouth P a).S))) ''
      (V a).face.sectionAt u := (T.tube a).terminal _ u

theorem arm_meets (a : P.Socket) (x : Label (P.count a)) (u : Depth) (z : unitInterval)
    (v : Depth) : T.arm a (x,u,z) ∈ B.relief P v ↔ z = 0 ∧ u = v := by
  have start : T.arm a (x,u,0) ∈ B.relief P u := ((T.on_seat a u).subset (mem_range_self x)).1
  constructor
  · intro h
    have hz : z = 0 := by
      let p := (T.tube a).route (x,u,z)
      have c := (T.tube a).bound (B.mouth P a).face.pos (x,u,z)
      exact c.2.1.mp (B.contact_only P a (p 0,p 1) c.1.1 v (by rw [from_level]; exact h))
    subst z
    rw [← B.shell_image] at start h
    obtain ⟨p,e⟩ := start
    obtain ⟨q,f⟩ := h
    exact ⟨rfl,(Prod.mk.inj ((B.bilateral P).injective (e.trans f.symm))).2⟩
  rintro ⟨rfl,rfl⟩; exact start

def strands := B.shell P '' B.laid P ∪ ⋃ a, T.arm a '' runs (P.count a)

theorem pipes : Pipes T.strands := by
  refine (B.shell_pipes P).attach _ ?_ ?_ ?_
  · intro a
    rw [arm,Sleeve.mount,image_comp]
    exact .rigid _ (T.tube a).pipes
  · intro a
    rw [B.laid_image]
    apply (T.tube a).seam _ (by linarith [(B.mouth P a).large])
    exact fun x hx y hy => B.straight_back P a x hx y
      (T.arm_reach a (image_subset_range _ _ hy))
  rintro a b ne _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
  exact T.arm_gap a b ne x y

theorem controlled : Secants T.strands (1/100) (1/130) := T.pipes.secants

#print axioms exists_of_size
#print axioms arm_meets
#print axioms pipes
#print axioms controlled

end Fan
end Diao
end
