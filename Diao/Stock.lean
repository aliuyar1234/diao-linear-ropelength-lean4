module

public import Diao.Production

/-!
Move a leaf from a supporting plane through the origin to the required
face, without scaling it. The support bound is common to all the pieces
below the threshold, irrespective of the number of diagrams.
-/

@[expose] public section

open Set Function Filter Topology Real
open scoped InnerProductSpace

noncomputable section
namespace Diao

def Tile.Behind (X : Tile) (i : Bool) (d : ℝ) :=
  ∀ x ∈ X.target, signed i (x 0) ∈ Icc (-d) 0 ∧ |x 1| ≤ d ∧ |x 2| ≤ d

variable {D : Diagram} {S : Theater D} {d m M δ : ℝ} {b : Box} {s : Counts} {i : Bool} {X : Tile}

def Theater.atPlane (S : Theater D) (p : S.Piece) (w d δ : ℝ) :=
  ∀ (i : Bool) (q : Pose), ∃ X : Tile, X.src = S.src p ∧ X.RigidSpot ∧ X.Behind i d ∧
    Secants (X.trace S.strands) δ δ ∧
    X.Shows S.strands δ ((rowOf (S.roster p) (S.size p).windows w q).front (cube 0) i)

def Theater.stock (S : Theater D) (N : ℕ) (d δ : ℝ) : Prop :=
  ∀ p, (S.size p).order ≤ N → ∀ R : ℕ, 0 < R → (S.size p).ends ≤ R*R → R ≤ N →
    S.atPlane p (L R) d δ

def anchor (b : Box) (i : Bool) := shift (signed i (b.x/2))

lemma Lineup.anchor (q : Lineup) (b : Box) (i : Bool) :
    (q.front (cube 0) i).move (Diao.anchor b i) = q.front b i := by
  refine Boundary.compare ?_ ?_
  · intro x
    obtain ⟨y,rfl⟩ := (Diao.anchor b i).surjective x
    rw [Boundary.offset]
    change ⟪bearing (some i),y⟫_ℝ - (0:ℝ)/2 =
      ⟪bearing (some i),Diao.anchor b i y⟫_ℝ - b.x/2
    rw [bearing_side,bearing_side,Diao.anchor,shift_at]
    change signed i (y 0) - 0/2 = signed i (signed i (b.x/2)+y 0) - b.x/2
    cases i <;> simp [signed]
  have eq (z) : Diao.anchor b i (dock (cube 0) (some i) z) = dock b (some i) z := by
    rw [Diao.anchor,shift_at]; cases i <;> simp [signed,dock,cube]
  intro p y
  change (∃ z, q.shows p z ∧ (Diao.anchor b i).symm y = dock (cube 0) (some i) z) ↔ _
  simp only [AffineIsometryEquiv.symm_apply_eq,eq,front]

lemma Tile.Behind.into (h : X.Behind i d)
    (big : 2*d ≤ min b.x (min b.y b.z)) : (X.move (anchor b i)).target ⊆ b.region := by
  rw [Tile.move_target]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨⟨lo,hi⟩,y,z⟩ := h x hx
  rw [le_min_iff,le_min_iff] at big
  change |signed i (b.x/2) + x 0| ≤ b.x/2 ∧ |0+x 1| ≤ b.y/2 ∧ |0+x 2| ≤ b.z/2
  rw [zero_add,zero_add,abs_le]
  refine ⟨?_,by linarith,by linarith⟩
  cases i <;> simp [signed] at lo hi ⊢ <;> constructor <;> linarith

lemma Node.large (h : Node s ((32*d)^3) m b) (hd : 1 ≤ d) :
    2*d ≤ min b.x (min b.y b.z) := by
  have half : (1:ℝ)/2 ≤ V m := by
    have hm := h.1
    have p := rpow_le_one_of_one_le_of_nonpos hm (by norm_num : -(1/168:ℝ) ≤ 0)
    unfold V; nlinarith
  have dp : 0 < d := by linarith
  have vol := (mul_le_mul_of_nonneg_left half (by positivity : 0 ≤ (32*d)^3)).trans h.2.2.2.volume
  obtain ⟨a,ha,⟨dx,x⟩,⟨dy,y⟩,⟨dz,z⟩⟩ := h.2.2.2.aspect
  have less := mul_le_mul (mul_le_mul x y (ha.le.trans dy) (by positivity)) z (ha.le.trans dz)
    (by positivity)
  have hi : 2*d ≤ a := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) ha.le
    have sum := vol.trans less
    ring_nf at sum ⊢
    linarith only [sum,show 0 ≤ d^3 from by positivity]
  exact le_min (hi.trans dx) (le_min (hi.trans dy) (hi.trans dz))

lemma Tile.Shows.narrow {C : Set Space} {P : Boundary} (h : X.Shows C d P) (le : δ ≤ d) :
    X.Shows C δ P :=
  ⟨h.values,fun y hy near => h.collar y hy (by linarith)⟩

lemma Node.limits {A : ℝ} (h : Node s A m b) (stop : m < M) :
    s.order ≤ ⌈7*M⌉₊ ∧ rows m ≤ ⌈7*M⌉₊ := by
  have pow (k : ℕ) (r : ℝ) (hr : 1 ≤ r) : (k:ℝ) ≤ (k:ℝ)^r := by
    rcases Nat.eq_zero_or_pos k with rfl|pos
    · rw [Nat.cast_zero]; positivity
    exact self_le_rpow_of_one_le (by exact_mod_cast pos) hr
  have hm := h.1
  have hw := h.2.1
  unfold Counts.weight at hw
  have hi := Nat.le_ceil (7*M)
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    unfold Counts.order; push_cast
    refine max_le (by linarith) ?_
    linarith only [pow s.ends (7/4) (by norm_num),pow s.windows 84 (by norm_num),hw,hm,stop,hi,
      Nat.cast_nonneg (α := ℝ) s.ends,Nat.cast_nonneg (α := ℝ) s.windows]
  exact Nat.ceil_mono ((rpow_le_self_of_one_le hm (by norm_num : (2:ℝ)/7 ≤ 1)).trans (by linarith))

theorem Theater.stock.leaves (h : S.stock ⌈7*M⌉₊ d δ) (hd : 1 ≤ d) :
    (S.atlas δ).Leaves ((32*d)^3) M δ := by
  intro p m b node stop q
  obtain ⟨lim,slots⟩ := node.limits stop
  obtain ⟨hp,pop⟩ := node.population le_rfl
  obtain ⟨X,src,spot,holds,ink,showing⟩ := h p lim _ hp pop slots q.1 q.2
  have face := showing.move (anchor b q.1)
  rw [Lineup.anchor] at face
  refine ⟨X.move (anchor b q.1),⟨src,holds.into (node.large hd),face⟩,spot.move _,?_⟩
  rw [Tile.move_trace]; exact ink.rigid _

#print axioms Node.large
#print axioms Lineup.anchor
#print axioms Theater.stock.leaves

end Diao
end
