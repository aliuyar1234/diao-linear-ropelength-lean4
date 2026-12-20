module

public import Diao.Bench

/-!
The second induction, used only below the volume cutoff. A crossing may
be isolated at a cost of four extra ends and one extra window, or a
chord separated off at no cost in ends. In either case the remainder
loses at least one unit of fuel. We can afford exponential space here,
provided the bound is independent of the starting knot.
-/

@[expose] public section

open Set Function

noncomputable section
namespace Diao

def Counts.fuel (s : Counts) := 6*s.crossings+s.ends+s.windows

namespace Theater

variable {D : Diagram} {S : Theater D} {p l k : S.Piece} {R : ℕ} {w d δ b G : ℝ}

def base (S : Theater D) (d δ : ℝ) (p : S.Piece) : Prop :=
  (S.size p).windows ≤ 1 ∧ S.atPlane p 0 d δ

def less (S : Theater D) (d δ : ℝ) (p l : S.Piece) : Prop :=
  (S.size l).ends ≤ (S.size p).ends+4 ∧
    (S.base d δ l ∨ (S.size l).fuel < (S.size p).fuel)

def Peels (S : Theater D) (d δ : ℝ) : Prop :=
  ∀ p, S.base d δ p ∨ ∃ l k, S.cut p l k ∧ S.less d δ p l ∧ S.less d δ p k

theorem base.atPlane (h : S.base d δ p) (le : d ≤ b) (w : ℝ) : S.atPlane p w b δ := by
  intro i q
  obtain ⟨X,src,spot,hold,sec,showing⟩ := h.2 i q
  refine ⟨X,src,spot,?_,sec,?_⟩
  · intro x hx
    obtain ⟨⟨a,c⟩,y,z⟩ := hold x hx
    exact ⟨⟨by linarith,c⟩,y.trans le,z.trans le⟩
  have same (x z) : (rowOf (S.roster p) (S.size p).windows w q).shows x z ↔
      (rowOf (S.roster p) (S.size p).windows 0 q).shows x z := by
    unfold Lineup.shows
    refine exists_congr fun j => and_congr_right fun hj => ?_
    have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hj.trans_le h.1))
    simp [zero,Lineup.spot,rowOf]
  convert showing using 1
  exact Boundary.compare (fun _ => rfl) fun x y => exists_congr fun z => and_congr_left' (same x z)

theorem cut.atPlane (h : S.cut p l k) (hr : 0 < R) (small : δ ≤ 1/130)
    (sizes : ∀ g, (S.size (triple p l k g)).ends ≤ 4*R*(4*R))
    (bench : Bench (spanOf (S.size p).windows (4*R)) G d b)
    (hl : S.atPlane l (L (4*R)) d δ) (hk : S.atPlane k (L (4*R)) d δ) : S.atPlane p (L R) b δ := by
  intro i q
  obtain ⟨dis,more,fill⟩ := h
  obtain ⟨s,ok⟩ := fill (4*R) (by positivity) sizes
  let w := triple (L R) (L (4*R)) (L (4*R))
  have fit (t : Gate) : L (4*R)/4 ≤ w t ∧ w t ≤ L (4*R) := by
    rcases t with _|(_|_) <;> constructor <;> simp [w,triple,L] <;>
      linarith [Nat.cast_nonneg (α := ℝ) R]
  have first : (cube b).First (cube b) := ⟨.inl rfl,le_rfl,le_rfl⟩
  obtain ⟨x,y,spec⟩ := ok.between (B₁ := cube 0) (B₂ := cube 0) (o := 0) (t₁ := -G) (t₂ := G)
    more first bench.wide (by simp [cube]) (by simp [cube]) w fit i q
  obtain ⟨X,a,spot,hx,cx,lf⟩ := hl true x
  obtain ⟨Y,e,_,hy,cy,rf⟩ := hk false y
  refine bench.join (X := X) (Y := Y) ?_ small ?_ spot hx hy cx cy lf rf
  · rw [a,e]; exact spec
  rw [a,e]; exact dis

private theorem expand (hd : 1 ≤ d) (n N : ℕ) : ∃ b ≥ d,
    ∀ h ≤ n, ∀ R ≤ N, 0 < R → ∃ G, Bench (spanOf h (4*R)) G d b := by
  let G := 1000*spanOf n (4*N)
  have hg : 0 ≤ G := by unfold G spanOf L; positivity
  refine ⟨2*d+8*G,by linarith,?_⟩
  intro h hn R le hr
  have large : 1 ≤ L (4*R) := by
    have a : (1:ℝ) ≤ R := by exact_mod_cast hr
    unfold L; push_cast; linarith
  refine ⟨G,?_,?_,by linarith,le_rfl⟩
  · unfold spanOf
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  unfold G spanOf L
  gcongr

private theorem induction_bound (hd : 1 ≤ d) (small : δ ≤ 1/130) (n N : ℕ) :
    ∃ b ≥ d, ∀ {D : Diagram} {S : Theater D}, S.Peels d δ → ∀ p, (S.size p).fuel < n →
      ∀ R ≤ N, 0 < R → (S.size p).ends ≤ R*R → S.atPlane p (L R) b δ := by
  induction n generalizing N with
  | zero => exact ⟨d,le_rfl,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨a,da,left⟩ := ih (4*N)
    obtain ⟨b,ab,room⟩ := expand (hd.trans da) n N
    refine ⟨b,da.trans ab,?_⟩
    intro D S peel p f R rn hr enough
    rcases peel p with primitive|⟨l,k,c,h,e⟩
    · exact primitive.atPlane (da.trans ab) _
    have win : (S.size p).windows ≤ n := by unfold Counts.fuel at f; omega
    obtain ⟨G,bench⟩ := room _ win R rn hr
    have wide : (S.size p).ends+4 ≤ 4*R*(4*R) := by nlinarith
    have child (t) (lower : S.less d δ p t) : S.atPlane t (L (4*R)) a δ := by
      rcases lower with ⟨le,primitive|less⟩
      · exact primitive.atPlane da _
      exact left peel t (by omega) _ (by omega) (by positivity) (le.trans wide)
    refine c.atPlane hr small ?_ bench (child _ h) (child _ e)
    rintro (_|(_|_))
    · exact (Nat.le_add_right _ _).trans wide
    · exact h.1.trans wide
    exact e.1.trans wide

theorem stock_of_peels (hd : 1 ≤ d) (small : δ ≤ 1/130) (N : ℕ) :
    ∃ b ≥ (1:ℝ), ∀ {D : Diagram} {S : Theater D}, S.Peels d δ → S.stock N b δ := by
  obtain ⟨b,hb,make⟩ := induction_bound hd small (2*N+1) N
  refine ⟨b,hd.trans hb,?_⟩
  intro D S lowers p lim R pos size le
  exact make lowers p (by unfold Counts.fuel; unfold Counts.order at lim; omega) R le pos size

end Theater

#print axioms Theater.base.atPlane
#print axioms Theater.cut.atPlane
#print axioms Theater.stock_of_peels

end Diao
end
