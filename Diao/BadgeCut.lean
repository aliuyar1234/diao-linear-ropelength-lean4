module

public import Diao.Transfers

/-!
Use one specified face for integer descent. When crossings remain we
specify the shape of its shrunken negative side. One crossing and four
ends follow from this shape, even for a loop in the original diagram.
-/

@[expose] public section

open Set Function Metric

noncomputable section
namespace Diao.Material

open Diagram (ray ray_norm ray_eq)
open Mesh (lone bit)

variable {D : Diagram} {g : D.Guard} {p : Material g}

def Badge (p : Material g) : Prop := ∃ (c : D.crossings) (s : ℝ),
  s ∈ Ioc (3:ℝ) 4 ∧ p.U = (g.disk c).land '' closedBall 0 s

theorem Badge.one (a : p.Badge) : p.size.crossings = 1 := by
  obtain ⟨c,s,hs,u⟩ := a
  have at_zero (j : D.crossings) : D.upper j ∈ (g.disk j).square :=
    ⟨0,mem_closedBall_self (by norm_num),(g.disk j).origin⟩
  have eq : p.active = {(c:Space)} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨⟨c.property,?_⟩,?_⟩
    · change D.upper c ∈ p.U
      rw [u]; exact ⟨0,mem_closedBall_self (by linarith [hs.1]),(g.disk c).origin⟩
    rintro x ⟨hx,h⟩
    let i : D.crossings := ⟨x,hx⟩
    have m : D.upper i ∈ (g.disk c).square := image_mono (closedBall_subset_closedBall hs.2) (u.subset h)
    exact congrArg Subtype.val (show i = c by
      by_contra n; exact disjoint_left.mp (g.separate n) (at_zero i) m)
  exact ncard_eq_one.mpr ⟨_,eq⟩

theorem Badge.four (a : p.Badge) : p.size.ends = 4 := by
  obtain ⟨c,s,hs,u⟩ := a
  have pos : 0 < s := by linarith [hs.1]
  let X := g.disk c
  let f (z : Bool × Bool) := X.land (ray z.1 (signed z.2 s))
  have inj : Injective f := by
    rintro ⟨a,b⟩ ⟨i,j⟩ e
    have h := ray_eq (X.emb.injective e)
    cases b <;> cases j <;> simp [signed] at h ⊢ <;> grind
  have all : range f = frontier p.U ∩ D.upper '' D.knot := by
    rw [u,← (Paint.inside (isCompact_closedBall 0 s) X.emb.continuous.continuousOn
      X.emb.injective.injOn).2,frontier_closedBall _ pos.ne']
    apply subset_antisymm
    · rintro _ ⟨⟨b,d⟩,rfl⟩
      exact ⟨⟨_,show ray b (signed d s) ∈ sphere 0 s by
        rw [mem_sphere_zero_iff_norm,ray_norm,abs_signed,abs_of_pos pos],rfl⟩,
        _,X.covers b (signed d s) (by rw [abs_signed,abs_of_pos pos]; exact hs.2),X.axes _ _⟩
    rintro _ ⟨⟨q,hq,rfl⟩,x,hx,he⟩
    rw [mem_sphere_zero_iff_norm] at hq
    obtain ⟨b,t,rfl⟩ := X.only _ hx q (hq.le.trans hs.2) he
    obtain rfl := X.emb.injective (he.symm.trans (X.axes _ _))
    rw [ray_norm] at hq
    rcases le_total 0 t with h|h
    · exact ⟨(b,true),by simp [f,signed,← hq,abs_of_nonneg h,X]⟩
    exact ⟨(b,false),by simp [f,signed,← hq,abs_of_nonpos h,X]⟩
  rw [← p.tally,p.end_bij.ncard_eq,p.point_range,← all,ncard_range_of_injective inj]
  simp

variable {V F : Type} {M : Mesh V F} {A : Scaffold p.size M}

def touches (A : Scaffold p.size M) (f : F) := {i | M.incident (A.window i) f}.ncard

def Feature (p : Material g) (A : Scaffold p.size M) (load : Sym2 V → ℕ) (f : F) : Prop :=
  (0 < p.size.crossings → M.faceCost load f = 4) ∧
  (p.size.crossings = 0 → 1 < p.h → M.faceCost load f = 0 ∧ touches A f = 2) ∧
  (p.size.crossings = 0 → p.h = 1 → 2 < p.size.ends → M.faceCost load f = 0 ∧
    touches A f = 1 ∧ {i | A.endAt i = f}.ncard = 2)

theorem lone_counts (cl : M.Closed) (f : F) (q : ℕ) :
    (A.counts (lone f) q false).windows = 1 ∧
    (A.counts (lone f) q true).windows + touches A f = p.h + 1 ∧
    (A.counts (lone f) q false).ends = {i | A.endAt i = f}.ncard + q := by
  refine ⟨by simp [Scaffold.counts,cl.none_inside],?_,by simp [Scaffold.counts,Mesh.on_face]⟩
  rw [Scaffold.counts,M.lone_outside]
  let X := {i | M.incident (A.window i) f}
  change Xᶜ.ncard + 1 + X.ncard = p.size.windows + 1
  rw [add_right_comm,ncard_compl_add_ncard,Nat.card_fin]

#print axioms Badge.one
#print axioms Badge.four
#print axioms lone_counts

end Diao.Material
end
