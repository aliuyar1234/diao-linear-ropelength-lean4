module

public import Diao.Stand

/-!
Read the outermost unit of each converter. The terminal sections are
small even on the two ends where the converter itself has width 4D.
-/

@[expose] public section

open Set hiding center
open Topology Function

noncomputable section
namespace Diao

open Rack Gate

variable {R k : ℕ} {D : ℝ} {B : Rack R k D} {P : Ledger R k} {V : ∀ a, Window (P.count a)}

namespace Rack

variable (B P)

theorem compact_hub : CompactSpace (B.Hub P) := by
  have : CompactSpace (B.skin P 0) := isCompact_iff_compactSpace.mp (B.compact P)
  have : ∀ a, CompactSpace (B.feet P a) := B.compact_foot P
  unfold Hub Flanges.Surface Flanges.Stock; infer_instance

def door : P.Socket → Gate := Sum.elim some (fun _ => none)

def basepoint : P.Socket → ℝ × ℝ
  | .inl _ => (0,-D)
  | .inr j => (B.site j,0)

def readPlane (g : Gate) (q : ℝ × ℝ) := if g = none then q.swap else q

lemma outerFrame (a : P.Socket) (q t) : B.frame P a (atLevel q t) =
    put D (L R) (door P a) (B.basepoint P a + readPlane (door P a) q)
      (t-10*(B.mouth P a).S) := by
  cases a with
  | inl b =>
    change _ = put _ _ (some b) ((0,-D)+q) (t-10*D)
    rw [side_frame,side,show 11*D+(t-10*D) = D+t by ring]
    simp only [Prod.fst_add,Prod.snd_add,zero_add,neg_add_eq_sub]; rfl
  | inr j =>
    change _ = put _ _ none ((B.site j,0)+q.swap) (t-10*L R)
    rw [top_frame,top,show 110*L R+(t-10*L R) = 100*L R+t by ring]
    simp only [Prod.fst_add,Prod.snd_add,zero_add,Prod.fst_swap,Prod.snd_swap]; rfl

theorem shell_court {x : Space} (h : x ∈ range (B.shell P)) :
    |x 1| ≤ 2*D ∧ x ∈ court D (L R) ∧ |x 0| ≤ D ∧ x 2 ≤ 100*L R := by
  obtain ⟨⟨p,u⟩,rfl⟩ := h
  obtain ⟨a,b,c,d⟩ := B.box P (B.thin u) ((B.shell_image P u).subset (mem_range_self p))
  have k := B.scale
  exact ⟨b,⟨by linarith,by linarith,abs_le.mpr ⟨c,by linarith⟩,fun _ => by linarith⟩,a,d⟩

theorem reach_court {a : P.Socket} {x : Space} (h : x ∈ B.reach P a) :
    |x 1| ≤ 2*D ∧ x ∈ court D (L R) := by
  have k := B.scale
  cases a with
  | inl b =>
    obtain ⟨s,⟨l,r⟩,e,u,v⟩ := B.reach_side P h
    have z := abs_le.mp v
    unfold court; rw [mem_ofPred_eq]
    rw [e,abs_signed,abs_of_nonneg (by linarith : 0 ≤ D+s)]
    exact ⟨u,by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,fun _ => by linarith⟩
  | inr j =>
    obtain ⟨⟨l,r⟩,u,v⟩ := B.reach_top P h
    have hy : |x 1| ≤ 2*D := by linarith [abs_sub_abs_le_abs_sub (x 1) (B.site j),B.width j]
    exact ⟨hy,by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,fun _ => r⟩

theorem reach_door {a : P.Socket} {g q t} (l : lane D g q) (ht : -1 < t)
    (h : put D (L R) g q t ∈ B.reach P a) : door P a = g := by
  have k := B.scale
  rcases a with b|j
  · obtain ⟨s,⟨u,_⟩,e,_⟩ := B.reach_side P h
    cases g with
    | some c =>
      rw [side] at e
      change signed c (11*D+t) = signed b (D+s) at e
      cases b <;> cases c <;> first | rfl | simp only [signed,ite_false,ite_true,Bool.false_eq_true] at e; linarith
    | none =>
      rw [top] at e
      have f := congrArg abs (show q.2 = signed b (D+s) from e)
      rw [abs_signed] at f
      linarith [l rfl,le_abs_self (D+s)]
  cases g with
  | none => rfl
  | some b =>
    have e := (B.reach_top P h).2.1
    rw [side] at e
    change |signed b (11*D+t)| ≤ _ at e
    rw [abs_signed] at e
    linarith [le_abs_self (11*D+t)]

end Rack

namespace Fan

variable (T : Fan B P V) (size : ∀ a, (V a).S ≤ L R)

lemma court_fit {x} (hx : x ∈ range T.rig.sew) : |x 1| ≤ 2*D ∧ x ∈ court D (L R) := by
  rcases T.contained hx with h|h
  · have u := B.shell_court P h; exact ⟨u.1,u.2.1⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact B.reach_court P hi

def edge (a : P.Socket) : Port (L R) where
  g := door P a
  site := B.basepoint P a
  n := P.count a
  panel := {
    map := ⟨fun p => readPlane (door P a) ((T.tube a).exit.map p), by
      unfold readPlane; split <;> fun_prop⟩
    inj := by
      intro x y eq
      change readPlane _ _ = readPlane _ _ at eq
      unfold readPlane at eq; split at eq
      · exact (T.tube a).exit.inj (Prod.swap_injective eq)
      exact (T.tube a).exit.inj eq
    bound := by
      intro x
      have h := ((T.tube a).exit.bound x).trans (mul_le_mul_of_nonneg_left (size a) (by norm_num : (0:ℝ) ≤ 2))
      simp only [ContinuousMap.coe_mk,readPlane]
      split; simpa [Prod.norm_def,max_comm] using h
      exact h
    gap := by
      intro i j ne
      have h := (T.tube a).exit.gap i j ne
      simp only [ContinuousMap.coe_mk,readPlane]
      split; simpa [Prod.dist_eq,max_comm] using h
      exact h }

theorem end_eq (a x u) : T.arm a (x,u,1) =
    put D (L R) (T.edge size a).g ((T.edge size a).point x u) 0 := by
  change B.frame P a ((T.tube a).route (x,u,1)) = _
  rw [(T.tube a).exit_at,B.outerFrame,sub_self]; rfl

theorem near_edge {g q t} (l : lane D g q) (ht : -1 < t)
    (h : put D (L R) g q t ∈ T.strands) :
    ∃ a, door P a = g ∧ ∃ j, (T.edge size a).point (label j) center = q := by
  have big := B.scale
  rcases h with h|h
  · obtain ⟨_,_,u,v⟩ := B.shell_court P (image_subset_range _ _ h)
    cases g with
    | some b =>
      rw [side] at u; change |signed b (11*D+t)| ≤ D at u
      rw [abs_signed] at u; linarith [le_abs_self (11*D+t)]
    | none => rw [top] at v; change 110*L R+t ≤ _ at v; linarith
  obtain ⟨a,ha⟩ := mem_iUnion.mp h
  obtain rfl := B.reach_door P l ht (T.arm_reach a (image_subset_range _ _ ha))
  obtain ⟨r,_,_,_,late,trace⟩ := (T.tube a).strands
  rw [arm,Sleeve.mount,image_comp,trace] at ha
  obtain ⟨x,hx,e⟩ := ha
  obtain ⟨j,s,_,rfl⟩ := mem_iUnion.mp hx
  rw [B.outerFrame] at e
  have eq := same e
  rw [late s (by linarith [eq.2,(B.mouth P a).large])] at eq
  refine ⟨a,rfl,j,?_⟩
  have key : (T.tube a).exit.map (label j,center) = (V a).points j := by
    simp only [Sleeve.exit,ContinuousMap.coe_mk,(T.tube a).leave]; rfl
  change B.basepoint P a + readPlane (door P a) ((T.tube a).exit.map (label j,center)) = q
  rw [key]; exact eq.1

def stand : Stand D (L R) P.Socket (B.Hub P) where
  port := T.edge size
  rim a := range (B.lip P a)
  ink := B.drawing P
  paint := T.rig.sew
  emb := T.embedded
  inside _ h := (T.court_fit h).2
  pipes := by rw [T.trace]; exact T.pipes
  fit a u := by
    rw [← range_comp']
    refine ((T.bijective_read a u).2.range_comp (fun x => T.arm a (x,u,1))).trans ?_
    exact congrArg range (funext fun x => T.end_eq size a x u)
  hits a j := by
    rw [T.trace]
    exact .inr (mem_iUnion.mpr ⟨a,(label j,center,1),mem_iUnion.mpr ⟨j,1,rfl⟩,
      T.end_eq size a (label j) center⟩)
  near g q t l ht _ h := T.near_edge size l ht (T.trace.subset h)

end Fan

#print axioms Fan.court_fit
#print axioms Fan.near_edge
#print axioms Fan.stand

end Diao
end
