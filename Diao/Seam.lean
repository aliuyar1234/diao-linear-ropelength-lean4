module

public import Diao.Needles

/-! A simple wall of the sphere, allowed to run *along* edges of the
drawing. The two sides are open. Only nodes on the wall enter its cost. -/

@[expose] public section

open Set Function Topology TauCeti

noncomputable section
namespace Diao.Plot
open Surgery (Sphere)

structure Seam where
  J : Set Sphere
  side : Bool → Set Sphere
  jordan : IsJordanCurve J
  shores : Shores J (side false) (side true)

variable {I : Type} {x y z : Sphere} {L : Set Sphere}

theorem arc_interior (a : Path x y) (i : Injective a) :
    a '' Ioo 0 1 = range a \ {x,y} := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t,⟨s,u⟩,rfl⟩
    refine ⟨mem_range_self _,?_⟩
    rintro (e|e)
    · exact s.ne' (i (e.trans a.source.symm))
    exact u.ne (i (e.trans a.target.symm))
  rintro _ ⟨⟨t,rfl⟩,n⟩
  exact ⟨t,⟨lt_of_le_of_ne bot_le (by rintro rfl; exact n (.inl a.source)),
    lt_of_le_of_ne le_top (by rintro rfl; exact n (.inr a.target))⟩,rfl⟩

theorem Edge.middle (a : Edge x y L) :
    IsConnected (L \ {x,y}) ∧ L ⊆ closure (L \ {x,y}) := by
  obtain ⟨e,_,i,_,_,rfl⟩ := a
  rw [← arc_interior e i]
  refine ⟨(isConnected_Ioo (show (0:unitInterval) < 1 from zero_lt_one)).image _
    e.continuous.continuousOn,?_⟩
  have h := image_closure_subset_closure_image (s := Ioo 0 1) e.continuous
  rwa [closure_Ioo zero_ne_one,show Icc (0:unitInterval) 1 = univ from Icc_bot_top,image_univ] at h

namespace Seam
variable (A : Seam) (S : Strings I)

lemma reg (b) : Region A.J (A.side b) := by cases b; exact A.shores.left; exact A.shores.right

lemma all {z} (m : z ∉ A.J) : z ∈ A.side false ∨ z ∈ A.side true := A.shores.full m

lemma opposite {b} (m : z ∈ A.side b) : z ∉ A.side (!b) := by
  cases b
  · exact disjoint_left.mp A.shores.apart m
  exact disjoint_left.mp A.shores.apart.symm m

lemma edge_side (a : Edge x y L) (miss : L \ {x,y} ⊆ A.Jᶜ) {b : Bool} (m : z ∈ L)
    (k : z ∈ A.side b) : L \ {x,y} ⊆ A.side b := by
  obtain ⟨con,sub⟩ := a.middle
  refine (A.reg b).absorb con.2 miss ?_
  rw [inter_comm]
  exact mem_closure_iff.mp (sub m) _ (A.reg b).op k

def Along := ∀ i, S.L i ⊆ A.J ∨ S.middle i ⊆ A.Jᶜ

lemma near (h : A.Along S) {i b} (m : z ∈ S.L i) (u : z ∈ A.side b) :
    S.middle i ⊆ A.side b := A.edge_side (S.arcs _) ((h i).resolve_left
      (fun a => (A.reg b).off u (a m))) m u

def cost := (S.X ∩ A.J).ncard

def Good {s : Counts} (P : Pins s Sphere) := A.Along S ∧
  (∀ b, P.mass (A.side b) ≤ 2*s.weight/3) ∧ P.mass (A.side false) + P.mass (A.side true) ≤ s.weight ∧
  ∀ m : ℝ, 1 ≤ m → s.weight ≤ m → (A.cost S:ℝ) ≤ 64*m^(1/2:ℝ)

end Seam

namespace Strings

variable (S : Strings I) {s : Counts} (P : Pins s Sphere)

theorem measure (z : Sphere) (a : range P.crossing ⊆ S.X) (b : range P.first ⊆ S.X)
    (d : range P.window ⊆ S.X) (room : S.X.ncard + 3 ≤ 64*s.order) :
    ∃ A : Seam, A.Good S P := by
  classical
  obtain ⟨T,o,ft,num⟩ := S.pads z
  let Z := S.add T ft o
  let _ := Z.fin.fintype
  have size : Fintype.card Z.X = Z.X.ncard := by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have sub : S.X ⊆ Z.X := subset_union_left
  have pos : 3 ≤ Fintype.card Z.X := size ▸ num ▸ ncard_le_ncard subset_union_right Z.fin
  let _ : Nonempty Z.X := Fintype.card_pos_iff.mp (by omega)
  have small : Fintype.card Z.X ≤ 64*s.order := by
    rw [size]; exact (ncard_union_le S.X T).trans (by rwa [num])
  obtain ⟨N,k,tr,ff,h,⟨stars⟩⟩ := Z.net.extend pos
  let _ : Fintype N.Pane := Fintype.ofFinite _
  let M := N.mesh tr
  let pick {n : ℕ} (f : Fin n ↪ Sphere) (u : range f ⊆ S.X) : Fin n ↪ Z.X :=
    ⟨fun i => ⟨_,sub (u (mem_range_self i))⟩,fun _ _ e => f.injective (congrArg Subtype.val e)⟩
  let B : Pins s Z.X := ⟨pick _ a,pick _ b,pick _ d⟩
  obtain ⟨t,_,⟨c⟩,short,bal⟩ := B.separator M h stars.spherical small
  let A : Seam := ⟨N.rail c.walk,fun e => N.side t (Mesh.bit e),N.loop _ c.simple,N.walls c⟩
  have pins (x) : N.p x = x.val := congrFun k.pins x
  have eq (e) : P.mass (A.side e) = (B.census M t).load e := by
    have sets {n} (f : Fin n ↪ Sphere) (u : range f ⊆ S.X) :
        f ⁻¹' A.side e = pick f u ⁻¹' M.inside t (Mesh.bit e) := by
      ext i
      have he : N.p (pick f u i) = f i := pins _
      rw [mem_preimage,← he]; exact N.vertex_side tr
    rw [B.load M h]
    unfold Pins.mass; rw [sets _ a,sets _ b,sets _ d]
  refine ⟨A,?_,fun e => eq e ▸ bal e,by rw [eq,eq]; exact Census.sum_le _,?_⟩
  · intro i
    let u : Z.X := ⟨_,sub (S.start i)⟩
    let v : Z.X := ⟨_,sub (S.stop i)⟩
    obtain ⟨adj,path⟩ := Z.has i (x := u) (y := v) rfl rfl
    have keep : N.line s(u,v) = S.L i := (k.same _ adj).trans path
    by_cases m : s(u,v) ∈ c.walk.edges
    · exact .inl fun _ a => (N.on_rail _).mpr ⟨_,m,keep.symm.subset a⟩
    refine .inr fun z j hit => m ((N.rail_inner _ (k.sub adj) ?_).mp hit)
    rw [Net.interiorEdge,pins,pins,keep]; exact j
  intro m hm hs
  have le : A.cost S ≤ (B.census M t).wall.ncard := by
    change _ ≤ {x | M.side t x = none}.ncard
    rw [M.on_belt,← ncard_image_of_injective _ N.inj]
    refine ncard_le_ncard ?_ (toFinite _)
    rintro z ⟨u,m⟩
    let y : Z.X := ⟨z,sub u⟩
    exact ⟨y,(N.on_wall c).mp ((pins y).symm ▸ m),pins _⟩
  exact (Nat.cast_le.mpr le).trans (CycleCut.wall_bound _ short hm hs)

#print axioms measure

end Strings
end Diao.Plot
end
