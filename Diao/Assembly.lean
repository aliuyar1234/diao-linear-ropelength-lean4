module

public import Diao.Cut
public import Diao.Pipes
public import Diao.Templates

/-!
The induction in Proposition 5.1, with explicit *local* hypotheses. A
request specifies the boundary data with which the parent wants a piece
back. It is chosen before seeing a realization. The parameter space is
one thickened punctured sphere (in coordinates ℝ³), cut into closed sets.
The maps on all points of those sets must fit, not just the strands.

This file does not construct the cuts, base templates or connectors of
the manuscript. See `LocalConstruction` for the missing existence result.
-/

@[expose] public section

open Set Metric

noncomputable section
namespace Diao

variable {D : Diagram} {A B M m u v δ r : ℝ} {b c : Box}

structure Atlas (D : Diagram) where
  Piece : Type
  root : Piece
  size : Piece → Counts
  initial : size root = ⟨D.n,0,0⟩
  cut : Piece → Piece → Piece → Prop
  src : Piece → Set Space
  whole : src root = univ
  split : ∀ {p l k}, cut p l k → Disjoint (src l) (src k)
  lift : Space → ℝ
  continuous : ContinuousOn lift D.knot
  over : D.KeepsOver lift
  Request : Piece → ℝ → Box → Type
  accepts : ∀ {p m b}, Request p m b → Tile → Prop

namespace Atlas

variable (S : Atlas D)

def strands := D.resolution S.lift

def Ready {p m b} (q : S.Request p m b) (X : Tile) :=
  X.src = S.src p ∧ X.target ⊆ b.region ∧ S.accepts q X

/-- The cutoff is fixed before the secant constants. A bounded number of
further joins is allowed at a leaf, with the same separation test. -/
def Leaves (A M r : ℝ) : Prop :=
  ∀ {p m b}, Node (S.size p) A m b → m < M → ∀ q : S.Request p m b,
    ∃ X, S.Ready q X ∧ X.RigidSpot ∧ Secants (X.trace S.strands) r r

/-- Data to check for one join, with the two children already translated.
No assignment of the strands of the parent, nor a bound on their secants,
is an input. The output boundary test is on the specific pasted map. -/
def Joint {p m b} (q : S.Request p m b) (c : Box) (o G δ : ℝ) (X Y : Tile) : Prop :=
  ∃ Z : Tile, Z.target ⊆ c.region ∧ X.src ∪ Y.src ∪ Z.src = S.src p ∧
    Pipes (Z.trace S.strands) ∧
    Inlet (X.trace S.strands) (Z.trace S.strands) (-ex) (-(o-G)) δ ∧
    Inlet (Y.trace S.strands) (Z.trace S.strands) ex (o+G) δ ∧
    ∃ (l : X.Fits Z) (k : Y.Fits Z), ∀ h : X.Fits Y,
      S.accepts q ((Tile.weld (h.attach l k)).move (b.restore c))

def Joins (A M δ : ℝ) : Prop :=
  ∀ {p l k m b c u v}, Node (S.size p) A m b → M ≤ m → S.cut p l k → b.First c →
    Scale m u → Scale m v → 0 < trim m → trim m ≤ 1/8 → Placed c m u v (gap (S.size p) m) →
    Node (S.size l) A u (c.child m u v) → Node (S.size k) A v (c.child m v u) →
    ∀ q : S.Request p m b, ∃ (i : S.Request l u (c.child m u v)) (j : S.Request k v (c.child m v u)),
    ∀ L R, S.Ready i L → S.Ready j R → S.Joint q c (offset c m u v) (trim m*c.x) δ
      (L.move (leftShift c m u v)) (R.move (rightShift c m u v))

private lemma roomy (s : Counts) (hm : 1 ≤ m) : 1 ≤ 1000 * gap s m := by
  have p : 0 < m := by linarith
  have pos : 0 < rows m := Nat.ceil_pos.mpr (by positivity)
  have r : (1:ℝ) ≤ rows m := by exact_mod_cast pos
  unfold gap
  nlinarith [Nat.cast_nonneg (α := ℝ) s.windows]

private lemma node {p : S.Piece} (tree : Layout S.size S.cut A M p m b) :
    Node (S.size p) A m b := by cases tree <;> assumption

/-- The constant `r` is fixed before induction. Neither the recursion depth
nor the relative populations of consecutive windows enter its choice. -/
theorem assemble (leaf : S.Leaves A M r) (joins : S.Joins A M δ)
    (small : r ≤ 1/130) (pos : 0 < δ) (collar : r ≤ δ) (unit : δ ≤ 1)
    {p : S.Piece} (tree : Layout S.size S.cut A M p m b) :
    ∀ q : S.Request p m b, ∃ X, S.Ready q X ∧ X.RigidSpot ∧ Secants (X.trace S.strands) r r := by
  induction tree with
  | leaf node stop => exact leaf node stop
  | @branch p l k m b c u v h go cut first su sv ht ht' room tl tr ihl ihr =>
    intro q
    have put := placement h first su sv ht ht' room
    have wide := unit.trans ((roomy (S.size p) h.1).trans put.gap)
    obtain ⟨i,j,join⟩ := joins h go cut first su sv ht ht' put (S.node tl) (S.node tr) q
    obtain ⟨L,hl,spot,cl⟩ := ihl i
    obtain ⟨R,hr,_,cr⟩ := ihr j
    let X := L.move (leftShift c m u v)
    let Y := R.move (rightShift c m u v)
    obtain ⟨Z,hz,src,pipes,il,ir,lz,rz,accept⟩ := join L R hl hr
    have left (x) (hx : x ∈ X.target) : x ∈ c.region ∧ x 0 ≤ offset c m u v - trim m*c.x := by
      unfold X at hx
      rw [Tile.move_target] at hx
      obtain ⟨w,hw,rfl⟩ := hx
      exact put.left _ (hl.2.1 hw)
    have right (y) (hy : y ∈ Y.target) : y ∈ c.region ∧ offset c m u v + trim m*c.x ≤ y 0 := by
      unfold Y at hy
      rw [Tile.move_target] at hy
      obtain ⟨w,hw,rfl⟩ := hy
      exact put.right _ (hr.2.1 hw)
    have fits : X.Fits Y := by
      apply Tile.Fits.disjoint
      · change Disjoint L.src R.src
        rw [hl.1,hr.1]
        exact S.split cut
      rw [disjoint_left]
      intro x hx hy
      linarith only [pos,wide,(left x hx).2,(right x hy).2]
    let W := Tile.weld (fits.attach lz rz)
    have inside : W.target ⊆ c.region := by
      unfold W
      rw [Tile.weld_target,Tile.weld_target]
      exact union_subset (union_subset (fun x hx => (left x hx).1) (fun y hy => (right y hy).1)) hz
    have good : S.Ready q (W.move (b.restore c)) := by
      refine ⟨src,?_,accept fits⟩
      rw [Tile.move_target]
      exact (image_mono inside).trans first.restore_maps.image_subset
    have flat : W.RigidSpot := ((spot.move _).weld fits).weld _
    refine ⟨_,good,flat.move _,?_⟩
    rw [Tile.move_trace]
    apply Secants.rigid
    unfold W
    rw [Tile.weld_trace,Tile.weld_trace]
    refine join_secants small collar wide (fun x hx => (left x (X.trace_sub _ hx)).2)
      (fun y hy => (right y (Y.trace_sub _ hy)).2) il ir ?_ ?_ pipes
    · rw [Tile.move_trace]; exact cl.rigid _
    rw [Tile.move_trace]; exact cr.rigid _

end Atlas

/-- `M` precedes the common size and secant constants. Neither the
global embedding nor the separation of the assembled curve is assumed. -/
def LocalConstruction : Prop :=
  ∀ M ≥ (4:ℝ), ∃ B ≥ (1:ℝ), ∃ δ ∈ Ioc (0:ℝ) (1/130), ∀ D : Diagram, 0 < D.n →
    ∃ S : Atlas D, Separator S.size S.cut ∧ S.Leaves (B^3) M δ ∧ S.Joins (B^3) M δ ∧
      Nonempty (S.Request S.root D.n (cube (B*(D.n:ℝ)^(1/3:ℝ))))

theorem tiled_of_local (localData : LocalConstruction) :
    ∃ B ≥ (1:ℝ), ∃ r ∈ Ioc (0:ℝ) 1, ∀ D : Diagram, 0 < D.n →
      ∃ (X : Tile) (h : Space → ℝ), X.src = univ ∧ X.RigidSpot ∧ ContinuousOn h D.knot ∧
        D.KeepsOver h ∧ X.target ⊆ (cube (B*(D.n:ℝ)^(1/3:ℝ))).region ∧
        Secants (X.trace (D.resolution h)) r r := by
  obtain ⟨M,hM,tree⟩ := layout_exists.{0}
  obtain ⟨B,hB,δ,⟨hd,small⟩,all⟩ := localData M hM
  have unit : δ ≤ 1 := by linarith
  refine ⟨B,hB,δ,⟨hd,unit⟩,?_⟩
  intro D pos
  obtain ⟨S,cuts,leaf,joins,⟨q⟩⟩ := all D pos
  have root : (S.size S.root).weight ≤ D.n := by
    rw [S.initial]; norm_num [Counts.weight]
  have lay := tree cuts hB (by exact_mod_cast pos : (1:ℝ) ≤ D.n) root
  obtain ⟨X,⟨src,inside,_⟩,spot,good⟩ := S.assemble leaf joins small hd le_rfl unit lay q
  exact ⟨X,S.lift,src.trans S.whole,spot,S.continuous,S.over,inside,good⟩

#print axioms Atlas.assemble
#print axioms tiled_of_local

end Diao
end
