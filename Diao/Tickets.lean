module

public import Diao.Grant

/-! Match the socket numbers with the parent and child tapes. -/

@[expose] public section

open Function Set

noncomputable section
namespace Diao.Material.Caps.Route.Slice.Stage

variable {D : Diagram} {g : D.Guard} {p : Material g} {C : Caps p}
  {q : ℕ} {R : C.Route q} {r : ℝ} {L : R.Slice r} (S : L.Stage)

abbrev Ports := Fan.Index S.T R.stays
abbrev gate := allocation S.T (R.side ∘ R.list)

def rank : S.Ports → ℕ
  | .inl (.inl b) => R.ticket b none
  | .inl (.inr i) => (S.slots.symm i).val.val
  | .inr (l,false) => R.ticket _ (some (R.berth (R.list l)))
  | .inr (l,true) => (R.list l).val.val

def old (j : Fin p.h) : S.Ports := by
  classical
  exact if k : C.pole j ∈ R.T.J then .inl (.inr (S.slots ⟨j,k⟩)) else .inr (R.list.symm ⟨j,k⟩,true)

def fresh (b) : Option (R.Keep b) → S.Ports
  | none => .inl (.inl b)
  | some i => .inr (R.list.symm i.val,false)

lemma parent (i : S.Ports) (h : S.gate i = none) : ∃ j, S.old j = i ∧ S.rank i = j.val := by
  rcases i with (b|a)|⟨l,_|_⟩
  · contradiction
  · refine ⟨S.slots.symm a,?_,rfl⟩
    rw [old,dite_eq_left (S.slots.symm a).property,S.slots.apply_symm_apply]
  · contradiction
  refine ⟨R.list l,?_,rfl⟩
  rw [old,dite_eq_right (R.list l).property,R.list.symm_apply_apply]

lemma current (b) (i : S.Ports) (h : S.gate i = some b) :
    ∃ j, S.fresh b j = i ∧ S.rank i = R.ticket b j := by
  rcases i with (c|a)|⟨l,_|_⟩
  · obtain rfl : c = b := Option.some.inj h; exact ⟨none,rfl,rfl⟩
  · contradiction
  · obtain rfl : R.side (R.list l) = b := Option.some.inj h
    exact ⟨some (R.berth (R.list l)),congrArg (fun x => Sum.inr (x,false)) (R.list.symm_apply_apply _),rfl⟩
  contradiction

lemma old_at (j) : S.gate (S.old j) = none ∧ S.rank (S.old j) = j.val := by
  rw [old]; split
  · rw [rank,S.slots.symm_apply_apply]; exact ⟨rfl,rfl⟩
  rw [rank,R.list.apply_symm_apply]; exact ⟨rfl,rfl⟩

lemma fresh_at (b j) : S.gate (S.fresh b j) = some b ∧ S.rank (S.fresh b j) = R.ticket b j := by
  rcases j with _|⟨j,rfl⟩
  · exact ⟨rfl,rfl⟩
  constructor
  · exact congrArg (some ∘ R.side) (R.list.apply_symm_apply j)
  rw [fresh,rank,R.list.apply_symm_apply]; rfl

namespace Children
variable {S} (Y : S.Children)

theorem order : Ranking S.gate (widths Y.f) S.rank := by
  have width (b) : widths Y.f (some b) = (R.counts b).windows := Y.windows b
  constructor
  · intro i
    cases h : S.gate i with
    | none => obtain ⟨j,_,e⟩ := S.parent i h; rw [e]; exact j.isLt
    | some b =>
      obtain ⟨j,_,e⟩ := S.current b i h
      rw [width,e]; exact ((R.number b).symm j).isLt
  · intro i j e k
    cases h : S.gate i with
    | none =>
      obtain ⟨a,u,v⟩ := S.parent i h
      obtain ⟨b,t,w⟩ := S.parent j (e.symm.trans h)
      exact u.symm.trans ((congrArg S.old (Fin.ext (v.symm.trans (k.trans w)))).trans t)
    | some b =>
      obtain ⟨a,u,v⟩ := S.current b i h
      obtain ⟨d,t,w⟩ := S.current b j (e.symm.trans h)
      have eq := (R.number b).symm.injective (Fin.ext (v.symm.trans (k.trans w)))
      exact u.symm.trans ((congrArg (S.fresh b) eq).trans t)
  rintro (_|b) k m
  · exact ⟨_,S.old_at ⟨k,m⟩⟩
  rw [width] at m
  obtain ⟨h,l⟩ := S.fresh_at b (R.number b ⟨k,m⟩)
  exact ⟨_,h,l.trans (congrArg Fin.val ((R.number b).symm_apply_apply _))⟩

def score (k : S.Starts) : Score (widths Y.f) S.m where
  positive := S.pos
  t := Nat.card R.Fork
  splits := R.forks
  j := Nat.card R.Whole
  stays := R.wholes
  P := S.T
  side := R.side ∘ R.list
  n l := p.n (R.list l)
  rank := S.rank
  order := Y.order
  size := S.fit
  small l := le_trans (Finset.single_le_sum (f := p.n) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (R.list l).val)) S.room
  start := k

lemma through (k) : (Y.score k).through = q := S.P.common false

#print axioms score

end Children
end Diao.Material.Caps.Route.Slice.Stage
end
