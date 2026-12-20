module

public import Diao.Fleet

/-!
Perpendicular transport with planar cuts, of different lengths if needed.
The interpolation interval depends on the transverse label. Using the same
interval on all fibres would not give the required flat end sections.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao

variable {w d e : ℝ} {q : ℝ × ℝ} {n : ℕ}

def knee (d e : ℝ) (q : ℝ × ℝ) (t : unitInterval) :=
  bend q (mix (q.2-d) (e-q.2) t)

lemma knee_range (h : q.2 < d) (k : q.2 < e) :
    range (knee d e q) = elbow 0 d e q.1 q.2 := by
  have eq : ⇑(shift 0) = id := by
    ext x i; fin_cases i <;> exact zero_add _
  rw [elbow_eq (by linarith : 0+q.2 ≤ d) k.le,eq,image_id,zero_add,
    ← mix_range (by linarith : q.2-d < e-q.2),← range_comp]
  rfl

lemma knee_start (h : q.2 ≤ d) : knee d e q 0 = !₂[d,q.1,q.2] := by
  ext i; fin_cases i <;> simp [knee,mix,bend,turn,h,sub_nonpos.mpr h]

lemma knee_end (h : q.2 ≤ e) : knee d e q 1 = !₂[q.2,q.1,e] := by
  have r : mix (q.2-d) (e-q.2) 1 = e-q.2 := by simp [mix]
  ext i; fin_cases i <;> simp [knee,r,bend,turn,h,sub_nonneg.mpr h]

namespace Patch

variable (P : Patch n w)

lemma widths (x) : |(P.map x).1| ≤ w ∧ |(P.map x).2| ≤ w := by
  simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using P.bound x

def corner (d e : ℝ) (p : Course n) := knee d e (P.map (p.1,p.2.1)) p.2.2

theorem corner_embedded (h : w < d) (k : w < e) : IsClosedEmbedding (P.corner d e) := by
  let _ : Fact (0 < Belt.period n) := ⟨Belt.pos n⟩
  let f (p : Course n) := P.map (p.1,p.2.1)
  have c : Continuous f := P.map.continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  have a : Continuous (fun p : Course n => (f p,mix ((f p).2-d) (e-(f p).2) p.2.2)) := by
    unfold mix; fun_prop
  apply (miter.continuous.comp a).isClosedEmbedding
  rintro ⟨x,u,t⟩ ⟨y,v,s⟩ eq
  have same := Prod.mk.inj (miter.injective eq)
  have xy : (x,u) = (y,v) := P.inj same.1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj xy
  have l := (le_abs_self _).trans (P.widths (x,u)).2
  have ts : t = s := mix_inj (by linarith : (P.map (x,u)).2-d < e-(P.map (x,u)).2) same.2
  rw [ts]

theorem corner_trace (h : w < d) (k : w < e) : P.corner d e '' runs n =
    ⋃ i, elbow 0 d e (P.points i).1 (P.points i).2 := by
  rw [runs,image_iUnion]
  apply iUnion_congr
  intro i
  have bound : (P.points i).2 ≤ w := (le_abs_self _).trans (P.widths _).2
  rw [← range_comp]; exact knee_range (bound.trans_lt h) (bound.trans_lt k)

theorem corner_pipes : Pipes (P.corner d e '' runs n) := by
  have eq : P.corner d e '' runs n = ⋃ i, bend (P.points i) ''
      range (mix ((P.points i).2-d) (e-(P.points i).2)) := by
    rw [runs,image_iUnion]
    apply iUnion_congr
    intro i; rw [← range_comp,← range_comp]; rfl
  rw [eq]; exact .bent _ P.gap

theorem corner_box (h : w < d) (k : w < e) (p : Course n) :
    let x := P.corner d e p
    x 0 ∈ Icc (-w) d ∧ |x 1| ≤ w ∧ x 2 ∈ Icc (-w) e ∧
    (x 0 = (P.map (p.1,p.2.1)).2 ∨ x 2 = (P.map (p.1,p.2.1)).2) := by
  let q := P.map (p.1,p.2.1)
  obtain ⟨a,b⟩ := P.widths (p.1,p.2.1)
  have lo : -w ≤ q.2 := (abs_le.mp b).1
  have hi : q.2 ≤ w := (abs_le.mp b).2
  have hx : P.corner d e p ∈ elbow 0 d e q.1 q.2 :=
    (knee_range (hi.trans_lt h) (hi.trans_lt k)).subset (mem_range_self _)
  obtain ⟨y,xx,zz,g⟩ := hx
  rw [zero_add] at g
  refine ⟨⟨?_,xx⟩,y.symm ▸ a,⟨?_,zz⟩,g.imp And.left And.left⟩
  · rcases g with ⟨e,_⟩|⟨_,e⟩; exact lo.trans_eq e.symm; exact lo.trans e
  rcases g with ⟨_,e⟩|⟨e,_⟩; exact lo.trans e; exact lo.trans_eq e.symm

theorem corner_start (h : w < d) (k : w < e) (p : Course n) :
    P.corner d e p 0 = d ↔ p.2.2 = 0 := by
  obtain ⟨x,u,t⟩ := p
  let q := P.map (x,u)
  have lo : q.2 ≤ w := (le_abs_self _).trans (P.widths _).2
  have start : P.corner d e (x,u,0) = !₂[d,q.1,q.2] := knee_start (lo.trans h.le)
  constructor
  · intro eq
    have z : P.corner d e (x,u,t) 2 = q.2 := (P.corner_box h k (x,u,t)).2.2.2.resolve_left
      fun e => (lo.trans_lt h).ne (e.symm.trans eq)
    have a : P.corner d e (x,u,t) = P.corner d e (x,u,0) := by
      rw [start]; ext i; fin_cases i; exacts [eq,rfl,z]
    exact congrArg (fun y : Course n => y.2.2) ((P.corner_embedded h k).injective a)
  intro eq; change t = 0 at eq
  rw [eq,start]; rfl

theorem corner_end (h : w < d) (k : w < e) (p : Course n) :
    P.corner d e p 2 = e ↔ p.2.2 = 1 := by
  obtain ⟨x,u,t⟩ := p
  let q := P.map (x,u)
  have lo : q.2 ≤ w := (le_abs_self _).trans (P.widths _).2
  have last : P.corner d e (x,u,1) = !₂[q.2,q.1,e] := knee_end (lo.trans k.le)
  constructor
  · intro eq
    have z : P.corner d e (x,u,t) 0 = q.2 := (P.corner_box h k (x,u,t)).2.2.2.resolve_right
      fun a => (lo.trans_lt k).ne (a.symm.trans eq)
    have a : P.corner d e (x,u,t) = P.corner d e (x,u,1) := by
      rw [last]; ext i; fin_cases i; exacts [z,rfl,eq]
    exact congrArg (fun y : Course n => y.2.2) ((P.corner_embedded h k).injective a)
  intro eq; change t = 1 at eq
  rw [eq,last]; rfl

end Patch

#print axioms Patch.corner_embedded
#print axioms Patch.corner_pipes
#print axioms Patch.corner_box
#print axioms Patch.corner_start
#print axioms Patch.corner_end

end Diao
end
