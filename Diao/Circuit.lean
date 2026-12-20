module

public import Diao.Rings

/-! The four-hit route isolates a single crossing. No edge of any
auxiliary triangulation has to circle that crossing. -/

@[expose] public section

open Function Set Topology Metric Filter

noncomputable section
namespace Diao
open Plot (Phase DialSquare Rings scale scale_pos scale_zero)
open Diagram (Grid ray ray_norm ray_eq)

namespace Diagram

def direction (i : Bool × Bool) : sphere (0:Grid) 1 :=
  ⟨ray i.1 (signed i.2 1),mem_sphere_zero_iff_norm.mpr (by rw [ray_norm,abs_signed,abs_one])⟩

lemma direction_inj : Injective direction := by
  rintro ⟨a,b⟩ ⟨i,j⟩ eq
  have e := ray_eq (show ray a (signed b 1) = ray i (signed j 1) from congrArg Subtype.val eq)
  cases b <;> cases j <;> simp [signed] at e ⊢ <;> grind

lemma times_direction (i : Bool × Bool) (r : ℝ) : r • (direction i).val = ray i.1 (signed i.2 r) := by
  obtain ⟨(_|_),(_|_)⟩ := i <;> simp [direction,ray,signed,Prod.smul_def]

theorem dial : ∃ (u : DialSquare) (f : Fin 4 ↪ ℝ), (∀ i, f i ∈ Ioo (0:ℝ) 1) ∧
    ∀ y ∈ Icc (0:ℝ) 1, u y ∈ range direction ↔ y ∈ range f := by
  obtain ⟨a⟩ := Plot.square_angle
  obtain ⟨x,h⟩ := ((finite_range direction).preimage a.injective.injOn).exists_notMem
  let u := (Homeomorph.addRight x).trans a
  have zero : u 0 ∉ range direction := by simpa [u] using (show a x ∉ range direction from h)
  let e : Fin 4 ≃ Bool × Bool := (Fintype.equivFinOfCardEq (by decide)).symm
  have each (i : Fin 4) : ∃ t ∈ Ioo (0:ℝ) 1, u t = direction (e i) := by
    obtain ⟨z,hz⟩ := u.surjective (direction (e i))
    obtain ⟨t,m,rfl⟩ := AddCircle.eq_coe_Ico z
    refine ⟨t,⟨m.1.lt_of_ne ?_,m.2⟩,hz⟩
    rintro rfl; rw [AddCircle.coe_zero] at hz; exact zero ⟨_,hz.symm⟩
  choose f m eq using each
  have inj : Injective f := fun i j h => e.injective (direction_inj
    ((eq i).symm.trans (h.symm ▸ eq j)))
  refine ⟨u,⟨f,inj⟩,m,fun y hy => ⟨?_,?_⟩⟩
  · rintro ⟨v,k⟩
    obtain ⟨i,rfl⟩ := e.surjective v
    have l : y < 1 := hy.2.lt_of_ne (by
      rintro rfl; rw [AddCircle.coe_period] at k; exact zero ⟨_,k⟩)
    refine ⟨i,AddCircle.injOn_coe_Ico 1 0 ?_ ?_ (u.injective ((eq i).trans k))⟩
    · rw [zero_add]; exact Ioo_subset_Ico_self (m _)
    rw [zero_add]; exact ⟨hy.1,l⟩
  rintro ⟨i,rfl⟩; exact ⟨_,(eq i).symm⟩

variable {D : Diagram} {c : D.crossings} (X : D.Star c)

lemma Star.directions {r : ℝ} (pos : 0 < r) (le : r ≤ 4) (w : sphere (0:Grid) 1) :
    X.land (r • w.val) ∈ D.upper '' D.knot ↔ w ∈ range direction := by
  have n : ‖r • w.val‖ = r := by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp w.property,mul_one,Real.norm_eq_abs,abs_of_pos pos]
  constructor
  · rintro ⟨x,h,e⟩
    obtain ⟨b,t,rfl⟩ := X.only _ h _ (n.trans_le le) e
    have hit := X.emb.injective (e.symm.trans (X.axes b t))
    rw [hit,ray_norm] at n
    obtain ⟨j,hj⟩ : ∃ j, t = signed j r := by
      rcases le_total 0 t with p|p
      · exact ⟨true,(abs_of_nonneg p).symm.trans n⟩
      exact ⟨false,by rw [← n,abs_of_nonpos p]; simp [signed]⟩
    refine ⟨(b,j),Subtype.ext (smul_right_injective Grid pos.ne' ?_)⟩
    dsimp only; rw [times_direction,hit,hj]
  rintro ⟨i,rfl⟩
  rw [times_direction]
  exact ⟨_,X.covers _ _ (by rw [abs_signed,abs_of_pos pos]; exact le),X.axes _ _⟩

end Diagram

namespace Material.Caps
variable {D : Diagram} {g : D.Guard} {p : Material g} (C : Caps p)

def Route.Central (R : C.Route 4) := (∀ j, C.pole j ∈ R.T.side true) ∧
  ∃ c : D.crossings, ∀ᶠ r in 𝓝 (0:ℝ), ∃ s ∈ Ioo (3:ℝ) 4,
    R.E.beyond r false = g.block c s ∧ g.block c s ⊆ interior p.U

theorem circuit (safe : g.Buffered p.U) (pos : 0 < p.size.crossings) :
    ∃ R : C.Route 4, R.Central := by
  let i : Fin p.size.crossings := ⟨0,pos⟩
  let c : D.crossings := ⟨_,(p.eye i).property.1⟩
  let X := g.disk c
  obtain ⟨s,hs,sub⟩ := safe.larger (c := c) (p.eye i).property.2
  obtain ⟨u,f,m,h⟩ := Diagram.dial
  obtain ⟨R⟩ := Rings.exists_for X.emb s u
  have sp : 0 < s := by linarith [hs.1]
  have rim : X.land '' sphere 0 s = R.T.J := by simpa [scale_zero sp] using (R.rim 0).trans R.E.wall
  have cross (k) : p.centre k ∉ R.T.J := by
    intro a
    let j : D.crossings := ⟨_,(p.eye k).property.1⟩
    have l := rim.symm.subset a
    have e : j = c := g.unique hs.2.le (image_mono sphere_subset_closedBall l)
    change D.upper j ∈ X.land '' sphere 0 s at l
    rw [e,← X.origin,X.emb.injective.mem_set_image,mem_sphere_zero_iff_norm,norm_zero] at l
    exact sp.ne l
  have right (j) : C.pole j ∈ R.T.side true := by
    have no : C.pole j ∉ g.block c s := fun a => C.pole_out j (interior_subset (sub a))
    apply R.T.either
    · exact fun a => no (image_mono sphere_subset_closedBall (rim.symm.subset a))
    rw [Bool.not_true,R.inner X.emb,scale_zero sp]; exact fun a => no (image_mono ball_subset_closedBall a)
  have track (x y : ℝ) (l : scale s x ≤ 4) (a : R.E.line (x,y) ∈ p.U) (b : y ∈ Icc (0:ℝ) 1) :
      R.E.line (x,y) ∈ C.shadow ↔ y ∈ range f := by
    rw [C.shadow_in a,Plot.Equator.line,Plot.wrap,R.rule,X.directions (scale_pos _ _) l,h y b]
  have here (y : ℝ) : R.E.line (0,y) ∈ interior p.U := sub (image_mono sphere_subset_closedBall
    (rim.symm.subset ((R.E.at_wall _).mpr rfl)))
  have hit (j) : f j ∈ Ioo (0:ℝ) 1 ∧ R.E.line (0,f j) ∉ range C.pole ∧
      Plot.Relief.Transverse R.E.line C.shadow (f j) := by
    refine ⟨m j,by rintro ⟨k,e⟩; exact C.pole_out k (e.symm ▸ interior_subset (here _)),0,?_⟩
    have ev : ∀ᶠ y in 𝓝 (f j), y ∈ range f ↔ y = f j := by
      filter_upwards [((finite_range f).sdiff (t := {f j})).isClosed.isOpen_compl.eventually_mem
        (show f j ∉ range f \ {f j} from fun a => a.2 rfl)] with y n
      exact ⟨fun k => by_contra fun a => n ⟨k,a⟩,fun k => ⟨_,k.symm⟩⟩
    filter_upwards [R.E.cont.continuousAt.eventually (isOpen_interior.eventually_mem (here (f j))),
      ((Plot.scale_cont s).comp continuous_fst).continuousAt.eventually
        (eventually_lt_nhds (by simpa [scale_zero sp] using hs.2)),
      continuous_snd.continuousAt.eventually ((isOpen_Ioo.eventually_mem (m j)).and ev)] with w a b d
    rw [zero_mul,add_zero,← d.2]; exact track _ _ b.le (interior_subset a) (Ioo_subset_Icc_self d.1)
  have no (j y) : R.E.line (0,y) ≠ C.pole j := fun e => C.pole_out j (e ▸ interior_subset (here y))
  let t : C.Route 4 := ⟨R.T,R.E,cross,f,hit,fun y hy _ k => (track 0 _
      (by rw [scale_zero sp]; exact hs.2.le) (interior_subset (here _)) hy).mp k,
    fun j a => ((R.T.reg _).off (right j) a).elim,fun _ => true,by
      rintro l (_|_) a
      · exact (R.T.opposite (right _) a).elim
      rfl,fun _ _ _ e => (no _ _ e).elim⟩
  refine ⟨t,right,c,?_⟩
  have ev := (isOpen_Ioo.eventually_mem hs).and
    (widen X.emb.continuous sp isOpen_interior sub)
  have l : Tendsto (fun r => scale s (-r)) (𝓝 0) (𝓝 s) := by
    simpa only [comp_def,neg_zero,scale_zero sp] using
      ((Plot.scale_cont s).comp continuous_neg).tendsto (0:ℝ)
  filter_upwards [l.eventually ev] with r k
  exact ⟨_,k.1,R.disk X.emb r,k.2⟩

#print axioms circuit

end Material.Caps
end Diao
end
