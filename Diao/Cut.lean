module

public import Diao.Layout
public import Diao.Length

/-!
From a short balanced cycle with local detours to the numerical separator
in the layout theorem. Each original end owns a separate initial segment
up to its first subdivision point. The argument below constructs the
charge for ends on the wrong side; it does not assume a bound on them
or on the degree of a window. The cycle theorem itself is not an import.
-/

@[expose] public section

open Set Real Function

noncomputable section
namespace Diao

def Counts.order (s : Counts) := max 4 (5*s.crossings + s.ends + s.windows)

/-- `none` denotes vertices on the cycle, the two other values denote
the strict sides before detours. Labels within each class are distinct. -/
structure Census (s : Counts) (V : Type) where
  side : V → Option Bool
  crossing : Fin s.crossings ↪ V
  first : Fin s.ends ↪ V
  window : Fin s.windows ↪ V

variable {s : Counts} {V : Type}

def Census.strict (c : Census s V) {k} (f : Fin k → V) (b : Bool) :=
  {i | c.side (f i) = some b}

def Census.wall (c : Census s V) := {i | c.side i = none}

def Census.load (c : Census s V) (b : Bool) : ℝ :=
  (c.strict c.crossing b).ncard + (c.strict c.first b).ncard * (s.ends:ℝ)^(3/4:ℝ) +
    (c.strict c.window b).ncard * (s.windows:ℝ)^(83:ℝ)

private lemma count_le {k : ℕ} (A : Set (Fin k)) : A.ncard ≤ k := by
  simpa only [Nat.card_fin] using A.ncard_le_card

private lemma split_le (c : Census s V) {k} (f : Fin k → V) :
    ((c.strict f false).ncard:ℝ) + (c.strict f true).ncard ≤ k := by
  have hd : Disjoint (c.strict f false) (c.strict f true) := by
    rw [disjoint_left]
    intro i hi hj
    exact Bool.false_ne_true (Option.some.inj (Eq.trans (Eq.symm hi) hj))
  exact_mod_cast (ncard_union_eq hd).symm.trans_le (count_le _)

theorem Census.sum_le (c : Census s V) : c.load false + c.load true ≤ s.weight := by
  have hp : (s.ends:ℝ)^(7/4:ℝ) = s.ends * (s.ends:ℝ)^(3/4:ℝ) := by
    rw [show (7/4:ℝ) = 1 + 3/4 by norm_num,rpow_add' (by positivity) (by norm_num),rpow_one]
  have hw : (s.windows:ℝ)^(84:ℝ) = s.windows * (s.windows:ℝ)^(83:ℝ) := by
    rw [show (84:ℝ) = 1 + 83 by norm_num,rpow_add' (by positivity) (by norm_num),rpow_one]
  unfold load Counts.weight
  rw [hp,hw]
  linarith only [split_le c c.crossing,
    mul_le_mul_of_nonneg_right (split_le c c.first) (by positivity : 0 ≤ (s.ends:ℝ)^(3/4:ℝ)),
    mul_le_mul_of_nonneg_right (split_le c c.window) (by positivity : 0 ≤ (s.windows:ℝ)^(83:ℝ))]

/-- Local data of the detoured cycle on the restored sphere. The two
open sides need only describe the picture along the subdivided graph.
Each transverse hit has its own slot in a cycle vertex's four half-edges.
No slot is needed for the passage through a split window. -/
structure CycleCut (s : Counts) (V : Type) where
  c : Census s V
  short : (c.wall.ncard:ℝ) ≤ √(8*(64*s.order:ℝ))
  balanced : ∀ b, c.load b ≤ 2*s.weight/3
  side : Bool → Set Space
  openSide : ∀ b, IsOpen (side b)
  separate : ∀ b, Disjoint (side b) (side (!b))
  loc : V → Space
  fixed : ∀ b i, loc i ∈ side b → c.side i = some b ∨ i ∈ c.wall
  tip : Fin s.ends → Space
  edge : Fin s.ends → Set Space
  connected : ∀ i, IsPreconnected (edge i)
  distinct : univ.PairwiseDisjoint edge
  starts : ∀ i, tip i ∈ edge i
  stops : ∀ i, loc (c.first i) ∈ edge i
  hits : Set Space
  exhaust : ∀ i, edge i ⊆ side false ∪ side true ∪ hits
  slot : hits ↪ c.wall × Fin 4

namespace CycleCut

variable (d : CycleCut s V)

def old (b : Bool) := {i | d.tip i ∈ d.side b}

def child (b : Bool) : Counts :=
  ⟨{i | d.loc (d.c.crossing i) ∈ d.side b}.ncard, (d.old b).ncard + d.hits.ncard,
    (d.c.strict d.c.window b).ncard + 1⟩

variable [Finite V]

private lemma slots : d.hits.ncard ≤ d.c.wall.ncard * 4 := by
  simpa only [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_fin] using
    Nat.card_le_card_of_injective _ d.slot.injective

private lemma mismatch (b : Bool) :
    {i | i ∈ d.old b ∧ d.loc (d.c.first i) ∉ d.side b}.ncard ≤ d.hits.ncard := by
  let M := {i | i ∈ d.old b ∧ d.loc (d.c.first i) ∉ d.side b}
  have hit (i : M) : ∃ x : d.hits, (x:Space) ∈ d.edge i := by
    by_contra bad
    have sub : d.edge i ⊆ d.side false ∪ d.side true := by
      intro x hx
      exact (d.exhaust _ hx).resolve_right (fun h => bad ⟨⟨x,h⟩,hx⟩)
    have cover : d.edge i ⊆ d.side b ∪ d.side (!b) := by
      cases b
      · exact sub
      rwa [Bool.not_true,union_comm]
    exact i.property.2 ((d.connected i).subset_left_of_subset_union
      (d.openSide b) (d.openSide _) (d.separate b) cover ⟨d.tip i,d.starts i,i.property.1⟩ (d.stops i))
  choose f hf using hit
  have inj : Injective f := by
    intro i j eq
    apply Subtype.ext
    exact pairwiseDisjoint_iff.mp d.distinct (mem_univ _) (mem_univ _)
      ⟨(f i:Space),hf i,by rw [eq]; exact hf j⟩
  let _ : Finite d.hits := Finite.of_injective _ d.slot.injective
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective _ inj

private lemma after {k} (f : Fin k ↪ V) (b : Bool) :
    {i | d.loc (f i) ∈ d.side b}.ncard ≤ (d.c.strict f b).ncard + d.c.wall.ncard := by
  have sub : {i | d.loc (f i) ∈ d.side b} ⊆ d.c.strict f b ∪ f ⁻¹' d.c.wall :=
    fun _ hi => d.fixed _ _ hi
  exact (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans (Nat.add_le_add_left
    (ncard_le_ncard_of_injOn f (fun _ hi => hi) f.injective.injOn) _))

theorem ends (b : Bool) :
    (d.child b).ends ≤ (d.c.strict d.c.first b).ncard + 9*d.c.wall.ncard := by
  have sub : d.old b ⊆ {i | d.loc (d.c.first i) ∈ d.side b} ∪
      {i | i ∈ d.old b ∧ d.loc (d.c.first i) ∉ d.side b} := by
    intro i hi
    by_cases h : d.loc (d.c.first i) ∈ d.side b
    · exact Or.inl h
    exact Or.inr ⟨hi,h⟩
  have bound := (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add (d.after d.c.first b) (d.mismatch b)))
  change (d.old b).ncard + d.hits.ncard ≤ _
  have slots := d.slots
  omega

private lemma power {k : ℕ} {p : ℝ} (h : 1 ≤ p) : (k:ℝ) ≤ (k:ℝ)^p := by
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · simp only [Nat.cast_zero]; positivity
  exact self_le_rpow_of_one_le (by exact_mod_cast pos) h

omit [Finite V] in
lemma wall_bound (c : Census s V) (short : (c.wall.ncard:ℝ) ≤ √(8*(64*s.order:ℝ)))
    {m : ℝ} (hm : 1 ≤ m) (hs : s.weight ≤ m) : (c.wall.ncard:ℝ) ≤ 64*m^(1/2:ℝ) := by
  have size : (s.order:ℝ) ≤ 7*m := by
    unfold Counts.order
    push_cast
    unfold Counts.weight at hs
    refine max_le (by linarith) ?_
    have hp := power (k := s.ends) (by norm_num : (1:ℝ) ≤ 7/4)
    have hw := power (k := s.windows) (by norm_num : (1:ℝ) ≤ 84)
    linarith only [hm,hs,hp,hw,Nat.cast_nonneg (α := ℝ) s.ends,Nat.cast_nonneg (α := ℝ) s.windows]
  apply short.trans
  rw [← sqrt_eq_rpow]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by linarith)]
  linarith

theorem side_bound {m : ℝ} (hm : 1 ≤ m) (hs : s.weight ≤ m) (b : Bool) :
    Side s (d.child b) m (d.c.load b) := by
  refine ⟨_,_,_,count_le (d.c.strict d.c.first b),count_le (d.c.strict d.c.window b),
    rfl,?_,?_,le_rfl⟩
  · have v : (d.child b).crossings ≤ (d.c.strict d.c.crossing b).ncard + d.c.wall.ncard :=
      d.after d.c.crossing b
    have hi := Nat.cast_le (α := ℝ) |>.mpr v
    rw [Nat.cast_add] at hi
    exact hi.trans (add_le_add_right (wall_bound d.c d.short hm hs) _)
  have hi := Nat.cast_le (α := ℝ) |>.mpr (d.ends b)
  push_cast at hi
  linarith only [hi,wall_bound d.c d.short hm hs]

end CycleCut

variable {P : Type*} {size : P → Counts} {cut : P → P → P → Prop}

def HasCuts (size : P → Counts) (cut : P → P → P → Prop) :=
  ∀ p, ∃ (V : Type) (_ : Finite V) (d : CycleCut (size p) V) (l r : P), cut p l r ∧
    size l = d.child false ∧ size r = d.child true

theorem HasCuts.separator (h : HasCuts size cut) : Separator size cut := by
  intro p m hm hs
  obtain ⟨V,i,d,l,r,hc,hl,hr⟩ := h p
  refine ⟨l,r,_,_,hc,d.c.sum_le.trans hs,?_,?_,hl.symm ▸ d.side_bound hm hs false,
    hr.symm ▸ d.side_bound hm hs true⟩
  · linarith only [hs,d.balanced false]
  linarith only [hs,d.balanced true]

#print axioms Census.sum_le
#print axioms CycleCut.ends
#print axioms HasCuts.separator

end Diao
end
