module

public import Diao.Mouth

/-!
One full join in its local frame. It is enough to test the two source
overlaps and the prescribed boundary values of the children. The physical
connector, the free space for its exterior route, all inlet estimates and
the output collar of the welded tile are conclusions.
-/

public section

open Set
open scoped InnerProductSpace

noncomputable section
namespace Diao.Concourse

variable {D w G o δ : ℝ} {C : Set Space} {b : Box} {X : Type} [TopologicalSpace X]
  [CompactSpace X] {s : Gate → Set X} {K : Set X} {r : ∀ g, Avenue D w g}
  (c : Concourse s K r) (len : ∀ g, (r g).span = bankLength D w G g)
  (f : CoreSource C s K) (q : Source C (inkOn (r none))) (h : c.Aligned f q)

include len h in
theorem span (bay : Bay b D G o) (n : (r none).narrow) (g : Gate) (small : δ ≤ 1/8)
    {Y Z : Tile} (row : Y.target ∪ Z.target ⊆ insideRow b D G o)
    (left : ∀ y ∈ Y.target, y 0 ≤ o-G) (right : ∀ y ∈ Z.target, o+G ≤ y 0)
    (lo : Y.src ∩ (f.src ∪ q.src) ⊆ (c.entry f (some false) G o).section)
    (ro : Z.src ∩ (f.src ∪ q.src) ⊆ (c.entry f (some true) G o).section)
    (lf : Y.Shows C δ (c.entry f (some false) G o))
    (rf : Z.Shows C δ (c.entry f (some true) G o)) :
    ∃ T : Tile, T.src = f.src ∪ q.src ∧ T.target ⊆ b.region ∧
      ∃ a : Mounted Y Z T C o G δ, ∀ h : Y.Fits Z,
        (Tile.weld (h.attach a.left a.right)).Shows C δ (outlet b g q) := by
  obtain ⟨u,land⟩ := bay.launch (len none) n g
  have far : Remote (Y.target ∪ Z.target) (shift o '' range u.route) :=
    fun x hx y hy => bay.remote x (row hx) y (land.sub hy)
  have l := c.flush f q len bay.wide u h (fun y hy => by
    rw [left_limit,bearing_side]; exact neg_le_neg (left y hy)) lo lf
  have k := c.flush f q len bay.wide u h (fun y hy => by
    rw [right_limit,bearing_side]; exact right y hy) ro rf
  rw [left_limit] at l
  rw [right_limit] at k
  have mount := c.mount_bridge len bay.wide u f q h small far l k
  refine ⟨_,rfl,?_,mount,?_⟩
  · apply (c.reaches len bay.wide u f q h).trans
    rintro _ ⟨x,hx|hx,rfl⟩
    · exact (bay.middle c len hx).1
    exact (land.sub (mem_image_of_mem _ hx)).1
  intro fit
  have tiny : δ ≤ 1/2 := by linarith
  apply Tile.Shows.weld _ (fit.attach mount.left mount.right) _ tiny
  · rw [bridge,Tile.weld_move]
    apply (land.shows tiny q).weld _ _ tiny
    rw [Tile.move_target]
    rintro _ ⟨x,hx,rfl⟩
    exact (bay.middle c len (f.target _ hx)).2 g
  rw [Tile.weld_target]
  exact fun y hy => bay.inner (row hy) g

#print axioms span

end Diao.Concourse
end
