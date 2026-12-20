module

public import Diao.Bond

/-!
Balancing by three-way intersection. Suppose that one strict side of
every fundamental cycle is large. Fill by the other side. At each
triangle there is a vertex common to all three large sides. Comparing
the fillings there determines the sum everywhere, contradicting the
vanishing of the boundary of the whole sphere.
-/

@[expose] public section

open Set Function
open scoped Classical

noncomputable section
namespace Diao.Mesh

variable {V F : Type} (M : Mesh V F)

def inside (t : F → Bit) (b : Bit) := {x | ∀ i, M.incident x i → t i = b}

def belt (t : F → Bit) := (M.inside t 0 ∪ M.inside t 1)ᶜ

structure Large (J : Set (Set V)) : Prop where
  full : univ ∈ J
  three : ∀ A ∈ J, ∀ B ∈ J, ∀ C ∈ J, ∃ x, x ∈ A ∧ x ∈ B ∧ x ∈ C

variable {M} {J : Set (Set V)} {P : V → Chain V} [Fintype F]

lemma Closed.off_belt (h : M.Closed) {x : V} {t : F → Bit}
    (e : ∀ y, M.graph.Adj x y → M.rim t (spike x y) = 0) : x ∉ M.belt t := by
  obtain ⟨f,hf⟩ := h.cover x
  have inside : x ∈ M.inside t (t f) := fun i hi => h.around e _ _ hi hf
  rcases bit_cases (t f) with a|a <;> rw [a] at inside
  · exact fun hx => hx (.inl inside)
  exact fun hx => hx (.inr inside)

lemma Closed.triangle_sum (h : M.Closed) (size : Large J) (P : V → Chain V)
    (f : F) {r s t : F → Bit} (a : M.rim r = loop P (M.a f) (M.b f))
    (b : M.rim s = loop P (M.b f) (M.c f)) (c : M.rim t = loop P (M.c f) (M.a f))
    (ar : M.inside r 0 ∈ J) (bs : M.inside s 0 ∈ J) (ct : M.inside t 0 ∈ J) :
    r+s+t = Pi.single f 1 := by
  have e : M.rim (r+s+t + Pi.single f 1) = 0 := by
    rw [rim_add,rim_add,rim_add,rim_single,a,b,c,triangle,ZModModule.add_self]
  obtain ⟨x,h₁,h₂,h₃⟩ := size.three _ ar _ bs _ ct
  obtain ⟨g,inc,diff⟩ := h.other x f
  have zero : (r+s+t + Pi.single f 1 : F → Bit) g = 0 := by
    simp [h₁ g inc,h₂ g inc,h₃ g inc,diff]
  apply bit_add.mp
  exact funext fun i => (h.uniform e i g).trans zero

variable [LinearOrder V] [Fintype V]

def sample (c : Chain V → F → Bit) (P : V → Chain V) (f : F) : Form V :=
  fun z => if z.1 < z.2 then c (loop P z.1 z.2) f else 0

omit [Fintype V] [Fintype F] in
lemma read_sample {x y : V} (ne : x ≠ y) (c : Chain V → F → Bit) (P : V → Chain V) (f : F) :
    edge x y (sample c P f) = c (loop P x y) f := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · simp [edge_apply,sample,lt,lt.not_gt]
  simp [edge_apply,sample,lt,lt.not_gt,reverse P y x]

private lemma conflict (h : M.Closed) (size : Large J) (P : V → Chain V)
    (c : Chain V → F → Bit)
    (ok : ∀ x y, M.graph.Adj x y → M.rim (c (loop P x y)) = loop P x y ∧
      M.inside (c (loop P x y)) 0 ∈ J) : False := by
  obtain ⟨g,_⟩ := h.cover M.conn.nonempty.some
  have diff : M.curl (sample c P g) = Pi.single g 1 := by
    funext f
    obtain ⟨a,r⟩ := ok _ _ (M.ab f)
    obtain ⟨b,s⟩ := ok _ _ (M.bc f)
    obtain ⟨d,t⟩ := ok _ _ (M.ca f)
    rw [curl_val,read_sample (M.ab f).ne,read_sample (M.bc f).ne,read_sample (M.ca f).ne]
    have eq := congrFun (h.triangle_sum size P f a b d r s t) g
    simpa only [Pi.add_apply,Pi.single_apply,eq_comm (a := g) (b := f)] using eq
  have z := DFunLike.congr_fun (h.constant 1) (sample c P g)
  rw [rim_val,diff] at z
  simp [Pi.single_apply] at z

theorem Paths.balance (paths : M.Paths P) (h : M.Closed) (size : Large J) :
    ∃ x y, M.graph.Adj x y ∧ ∃ t, M.rim t = loop P x y ∧ M.Bond t ∧ ∀ b, M.inside t b ∉ J := by
  by_contra bad
  have exists_fill (l : Chain V) : ∃ t, ∀ x y, M.graph.Adj x y → l = loop P x y →
      M.rim t = l ∧ M.inside t 0 ∈ J := by
    by_cases e : l = 0
    · refine ⟨fun _ => 0,fun _ _ _ _ => ⟨(h.constant 0).trans e.symm,?_⟩⟩
      simpa [inside] using size.full
    by_cases present : ∃ x y, M.graph.Adj x y ∧ l = loop P x y
    · obtain ⟨x,y,a,rfl⟩ := present
      obtain ⟨t,ht⟩ := filling (paths.1 x y a)
      have bond := paths.bond a ht (ht.trans_ne e)
      have miss : ¬ ∀ b, M.inside t b ∉ J := fun hh => bad ⟨x,y,a,t,ht,bond,hh⟩
      push Not at miss
      obtain ⟨b,hb⟩ := miss
      rcases bit_cases b with rfl|rfl
      · exact ⟨t,fun _ _ _ _ => ⟨ht,hb⟩⟩
      have eq : M.inside (fun i => t i+1) 0 = M.inside t 1 := by
        ext; simp only [inside,mem_ofPred_eq,bit_add]
      exact ⟨_,fun _ _ _ _ => ⟨(h.complement t).trans ht,eq.symm ▸ hb⟩⟩
    exact ⟨0,fun x y a e => (present ⟨x,y,a,e⟩).elim⟩
  choose c hc using exists_fill
  exact conflict h size P c (fun x y a => hc _ x y a rfl)

#print axioms Closed.triangle_sum
#print axioms Paths.balance

end Diao.Mesh
end
