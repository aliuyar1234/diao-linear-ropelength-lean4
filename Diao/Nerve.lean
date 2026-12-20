module

public import Diao.Mesh
public import Mathlib.Topology.Homotopy.Lifting

/-!
An independent topological substitute for the Euler count. A zero-curl
edge labelling defines a two-sheeted covering by translation on the open
vertex stars. Lift the identity; the sheet of the lift is constant on
each star. No contractibility of the pairwise overlaps is required.
-/

@[expose] public section

open Set Function Topology

noncomputable section
namespace Diao.Mesh

variable {V F X : Type} [TopologicalSpace X] {M : Mesh V F}

structure Stars (M : Mesh V F) (X : Type) [TopologicalSpace X] where
  star : V → Set X
  opened : ∀ i, IsOpen (star i)
  connected : ∀ i, IsConnected (star i)
  full : ∀ x, ∃ i, x ∈ star i
  meet : ∀ {i j}, M.graph.Adj i j → (star i ∩ star j).Nonempty
  face : ∀ {x i j k}, x ∈ star i → x ∈ star j → x ∈ star k →
    ∃ f, M.incident i f ∧ M.incident j f ∧ M.incident k f

variable {w : Form V}

private lemma diagonal (i : V) : edge i i w = 0 := by rw [edge_apply,ZModModule.add_self]

lemma potential (hc : M.curl w = 0) {f : F} {i j : V}
    (a : M.incident i f) (b : M.incident j f) :
    edge i j w = edge (M.a f) i w + edge (M.a f) j w := by
  have c := congrFun hc f
  rw [curl_val,Pi.zero_apply,flip (M.c f) (M.a f),bit_add] at c
  have t : edge (M.b f) (M.c f) w = edge (M.a f) (M.b f) w + edge (M.a f) (M.c f) w := by
    rw [← c,← add_assoc,ZModModule.add_self,zero_add]
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    simp only [diagonal,zero_add,add_zero,ZModModule.add_self,t,flip (M.b f) (M.a f),
      flip (M.c f) (M.a f),flip (M.c f) (M.b f)]
  exact add_comm _ _

namespace Stars

variable (S : M.Stars X)

private lemma transition (hc : M.curl w = 0) {x : X} {i j k : V}
    (a : x ∈ S.star i) (b : x ∈ S.star j) (c : x ∈ S.star k) :
    edge i j w + edge j k w = edge i k w := by
  obtain ⟨f,u,v,z⟩ := S.face a b c
  rw [potential hc u v,potential hc v z,potential hc u z,add_assoc,← add_assoc (edge _ j w),
    ZModModule.add_self,zero_add]

local instance bitTopology : TopologicalSpace Bit := ⊥
local instance bitDiscrete : DiscreteTopology Bit := ⟨rfl⟩

private def bundle (hc : M.curl w = 0) : FiberBundleCore V X Bit where
  baseSet := S.star
  isOpen_baseSet := S.opened
  indexAt x := (S.full x).choose
  mem_baseSet_at x := (S.full x).choose_spec
  coordChange i j _ u := u + edge i j w
  coordChange_self i x _ v := by rw [diagonal,add_zero]
  continuousOn_coordChange i j :=
    ((continuous_of_discreteTopology (f := fun u => u + edge i j w)).comp continuous_snd).continuousOn
  coordChange_comp i j k x h v := by rw [add_assoc,S.transition hc h.1.1 h.1.2 h.2]

include S in
theorem exact [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] : M.Exact := by
  intro w hc
  let B := S.bundle hc
  have cover : IsCoveringMap B.proj := IsCoveringMap.mk _ (fun _ => Bit)
    B.localTrivAt B.mem_localTrivAt_baseSet
  let x : X := Classical.arbitrary X
  obtain ⟨g,⟨_,hg⟩,_⟩ := cover.existsUnique_continuousMap_lifts (ContinuousMap.id X) x
    (⟨x,(0:Bit)⟩ : B.TotalSpace) rfl
  have id (y) : (g y).proj = y := congrFun hg y
  let val (i : V) (y : X) := (B.localTriv i (g y)).2
  have cont (i : V) : ContinuousOn (val i) (S.star i) := by
    refine ((B.localTriv i).continuousOn.comp g.continuous.continuousOn ?_).snd
    exact fun y hy => show (g y).proj ∈ S.star i from (id y).symm ▸ hy
  refine ⟨fun i => val i (S.connected i).nonempty.some,?_⟩
  intro i j hij
  obtain ⟨y,yi,yj⟩ := S.meet hij
  dsimp only
  rw [(S.connected i).2.constant (cont i) (S.connected i).nonempty.some_mem yi,
    (S.connected j).2.constant (cont j) (S.connected j).nonempty.some_mem yj]
  have a : y ∈ S.star (B.indexAt (g y).proj) := by rw [id]; exact B.mem_baseSet_at y
  have e := S.transition hc a yi yj
  let u : Bit := (g y).snd
  change _ = u + edge (B.indexAt (g y).proj) i w + (u + edge (B.indexAt (g y).proj) j w)
  rw [← e,add_add_add_comm,ZModModule.add_self,zero_add,← add_assoc,ZModModule.add_self,zero_add]

end Stars

#print axioms Stars.exact

end Diao.Mesh
end
