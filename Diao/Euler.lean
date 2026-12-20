module

public import Diao.Contour
import Mathlib.Algebra.Field.ZMod

/-!
Derive exactness from Euler's count, without a homology assumption. The
curl can be prescribed except at one face. Encoding a potential and such
prescribed curls in an edge vector uses two extra bits. If χ = 2, the
injection is a bijection. Its zero-curl part gives the desired primitive.
-/

@[expose] public section

open Function Set SimpleGraph
open scoped Classical

noncomputable section
namespace Diao.Mesh

variable {V F : Type} {M : Mesh V F} {w z : Form V}

def extract (M : Mesh V F) (w : Form V) : M.graph.edgeSet → Bit := fun e =>
  Sym2.lift ⟨fun a b => edge a b w,fun a b => DFunLike.congr_fun (flip a b) w⟩ e

theorem values (h : M.extract w = M.extract z) {x y} (a : M.graph.Adj x y) :
    edge x y w = edge x y z := congrFun h ⟨s(x,y),a⟩

theorem curls (h : M.extract w = M.extract z) : M.curl w = M.curl z := by
  funext f
  rw [curl_val,curl_val,values h (M.ab f),values h (M.bc f),values h (M.ca f)]

def grad (g : V → Bit) : Form V := fun z => g z.1

lemma curl_grad (M : Mesh V F) (g : V → Bit) : M.curl (grad g) = 0 := curl_diff g _ (by intros; rfl)

theorem recover {g k : V → Bit} {o : V} (h : M.extract (w+grad g) = M.extract (w+grad k))
    (e : g o = k o) : g = k := by
  have step (x y) (a : M.graph.Adj x y) : g x + k x = g y + k y := by
    have eq := values h a
    rw [map_add,map_add,add_right_inj] at eq
    change g x + g y = k x + k y at eq
    rw [← bit_add,add_add_add_comm,eq,ZModModule.add_self]
  funext x
  rw [← bit_add,on_walk (fun a => g a + k a) step (M.conn x o),bit_add]
  exact e

variable [Fintype F]

theorem Closed.free (h : M.Closed) (b : F) (f : F → Bit) :
    ∃ w, (∀ i, i ≠ b → M.curl w i = f i) ∧ (f = 0 → w = 0) := by
  by_cases ez : f = 0
  · exact ⟨0,by simp [ez],fun _ => rfl⟩
  let u := f - (∑ i, f i) • Pi.single b (1:Bit)
  have sub : u ∈ LinearMap.range M.curl := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    let t (i : F) := φ (Pi.single i 1)
    have e : M.rim t = 0 := by
      apply LinearMap.ext
      intro z
      have zero := (Submodule.mem_dualAnnihilator _).mp hφ _ (LinearMap.mem_range_self M.curl z)
      conv_lhs at zero => rw [← units (M.curl z),map_sum]
      rw [rim_val]
      refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) zero
      rw [map_smul,smul_eq_mul,mul_comm]
    have eq : φ f = (∑ i, f i) * t b := by
      conv_lhs => rw [← units f,map_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,smul_eq_mul,← h.uniform e i b]
    unfold u
    rw [map_sub,map_smul,smul_eq_mul,eq]; exact sub_self _
  obtain ⟨w,hw⟩ := sub
  exact ⟨w,fun i ne => by simp [hw,u,ne],fun a => (ez a).elim⟩

variable [Fintype V]

def Euler (M : Mesh V F) := Fintype.card V + Fintype.card F = M.graph.edgeSet.ncard + 2

theorem Closed.exact (h : M.Closed) (e : M.Euler) : M.Exact := by
  let o := M.conn.nonempty.some
  obtain ⟨b,_⟩ := h.cover o
  choose lift ok zero using h.free b
  let code : (V → Bit) × (F → Bit) → (M.graph.edgeSet → Bit) × Bit × Bit :=
    fun z => (M.extract (lift z.2 + grad z.1),z.1 o,z.2 b)
  have eq (f g) (i : F) (hi : i ≠ b) : M.curl (lift f + grad g) i = f i := by
    rw [map_add,curl_grad,add_zero,ok f i hi]
  have inj : Injective code := by
    rintro ⟨g,f⟩ ⟨k,l⟩ a
    obtain ⟨read,start,base⟩ := Prod.mk.inj a |>.imp_right Prod.mk.inj
    have ef : f = l := by
      funext i
      by_cases same : i = b
      · exact same.symm ▸ base
      exact (eq f g i same).symm.trans ((congrFun (curls read) i).trans (eq l k i same))
    subst l
    exact Prod.ext (recover read start) rfl
  have bij : Bijective code := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,?_⟩
    unfold Euler at e
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,← pow_add,e,Fintype.card_prod,
      Fintype.card_fun,fintypeCard_eq_ncard,Fintype.card_prod,pow_add,sq]
  intro w z
  obtain ⟨⟨g,f⟩,a⟩ := bij.2 (M.extract w,0,0)
  obtain ⟨read,_,base⟩ := Prod.mk.inj a |>.imp_right Prod.mk.inj
  have ef : f = 0 := by
    funext i
    by_cases same : i = b
    · subst i; exact base
    exact (eq f g i same).symm.trans (congrFun ((curls read).trans z) i)
  refine ⟨g,fun x y adj => ?_⟩
  change M.extract (lift f + grad g) = M.extract w at read
  rw [zero _ ef,zero_add] at read
  exact values read.symm adj

#print axioms Closed.free
#print axioms Closed.exact

end Diao.Mesh
end
