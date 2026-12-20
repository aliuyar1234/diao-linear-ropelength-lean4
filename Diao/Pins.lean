module

public import Diao.Petal
public import Diao.Guard

/-!
Read the ends from the prescribed tape, in whatever order it gives
them. The two rays of an active axis, both of them and no others,
must have the same height at the centre. An isolated crossing uses
both axes, a single chord uses one, an empty disk neither.
-/

@[expose] public section

open Function Set Metric

noncomputable section
namespace Diao

open Bowl Diagram
open Surgery (Sphere)

theorem label_inj {n : ℕ} : Injective (label (n := n)) := by
  intro i j e
  have k := congrArg (fun x => bare (x,Rack.center)) e
  rw [bare_mark,bare_mark] at k
  exact seat_inj (Prod.mk.inj k).1

variable {D : Diagram} {n : ℕ} {v : Space → ℝ} {s : ℝ} {f : Grid → Sphere} {r : Tape}

private def spoke (i : Bool × Bool) (t : ℝ) := ray i.1 (signed i.2 t)

private lemma spoke_norm (i : Bool × Bool) (t : ℝ) : ‖spoke i t‖ = |t| := by
  rw [spoke,ray_norm,abs_signed]

private lemma spoke_smul (i : Bool × Bool) (t : ℝ) : t • spoke i 1 = spoke i t := by
  rcases i with ⟨_|_,_|_⟩ <;> simp [spoke,signed,ray,Prod.smul_mk]

private lemma spoke_unique {i j} (hs : 0 < s) (h : spoke i s = spoke j s) : i = j := by
  rcases i with ⟨_|_,_|_⟩ <;> rcases j with ⟨_|_,_|_⟩ <;>
    simp [spoke,signed,ray] at h ⊢ <;> linarith

private lemma spoke_code (b : Bool) (t : ℝ) : ∃ i, i.1 = b ∧ spoke i |t| = ray b t := by
  rcases le_total 0 t with h|h
  · exact ⟨(b,true),rfl,by simp [spoke,signed,abs_of_nonneg h]⟩
  exact ⟨(b,false),rfl,by simp [spoke,signed,abs_of_nonpos h]⟩

theorem Bowl.axes_disk (hs : 3 < s) (cf : ContinuousOn f (closedBall 0 s))
    (inj : InjOn f (closedBall 0 s)) (a : Fringe D n (f '' sphere 0 s) r 0)
    (H : Set Bool) (σ : Bool → Option Bool) (dist : InjOn σ H)
    (lines : ∀ p, ‖p‖ ≤ s → ∀ u, (f p,u) ∈ D.onSphere v ↔
      ∃ b ∈ H, ∃ t, ray b t = p ∧ taper (σ b) |t| = u) :
    Nonempty (Disk D v (f '' closedBall 0 s) r) := by
  have sp : 0 < s := by linarith
  have rim_pt (i) : spoke i s ∈ sphere 0 s := by
    rw [mem_sphere_zero_iff_norm,spoke_norm,abs_of_pos sp]
  have at_end (i : Fin n) : ∃ j, j.1 ∈ H ∧ f (spoke j s) = a.edge (label i) := by
    obtain ⟨x,hx,e⟩ := (a.marks _).mpr (mem_range_self i)
    obtain ⟨p,hp,eq⟩ := a.full.subset (mem_range_self (label i))
    rw [mem_sphere_zero_iff_norm] at hp
    obtain ⟨b,hb,t,rfl,_⟩ := (lines p hp.le (D.press (v x))).mp ⟨x,hx,Prod.ext (e.trans eq.symm) rfl⟩
    rw [ray_norm] at hp
    obtain ⟨j,hj,hit⟩ := spoke_code b t
    rw [hp] at hit
    exact ⟨j,hj.symm ▸ hb,by rw [hit,eq]⟩
  choose c hc hit using at_end
  have unique : Injective c := by
    intro i j e
    apply label_inj; apply a.emb.injective
    rw [← hit,← hit,e]
  have all (j : Bool × Bool) (hj : j.1 ∈ H) : ∃ i, c i = j := by
    obtain ⟨x,eq⟩ := a.full.symm.subset (mem_image_of_mem f (rim_pt j))
    have ink := (lines _ (mem_sphere_zero_iff_norm.mp (rim_pt j)).le (taper (σ j.1) s)).mpr
      ⟨j.1,hj,signed j.2 s,rfl,show taper (σ j.1) |signed j.2 s| = taper (σ j.1) s by
        rw [abs_signed,abs_of_pos sp]⟩
    obtain ⟨y,hy,ey⟩ := ink
    obtain ⟨i,rfl⟩ := (a.marks x).mp ⟨y,hy,(congrArg Prod.fst ey).trans eq.symm⟩
    exact ⟨i,spoke_unique sp (inj (sphere_subset_closedBall (rim_pt _))
      (sphere_subset_closedBall (rim_pt _)) ((hit i).trans eq))⟩
  have small : n ≤ 4 := by simpa using Fintype.card_le_of_injective _ unique
  refine radial hs cf inj a small (fun i => σ (c i).1) ?_ ?_
  · intro i
    obtain ⟨j,hj⟩ := all ((c i).1,!(c i).2) (hc i)
    refine ⟨j,fun k e => ?_⟩
    have eq := dist (hc i) (hc k) e
    rcases eq_or_ne (c k).2 (c i).2 with h|h
    · exact .inl (unique (Prod.ext eq.symm h))
    refine .inr (unique ?_)
    rw [hj]; exact Prod.ext eq.symm ((by decide : ∀ x y : Bool, x ≠ y → x = !y) _ _ h)
  intro u _ unit match_end
  have axis (i : Fin n) (t : ℝ) : t • u (label i) = spoke (c i) t := by
    have p : s • u (label i) ∈ sphere 0 s := by
      rw [mem_sphere_zero_iff_norm,norm_smul,unit,Real.norm_eq_abs,abs_of_pos sp,mul_one]
    have e := inj (sphere_subset_closedBall p) (sphere_subset_closedBall (rim_pt _))
      ((match_end _).trans (hit i).symm)
    rw [← spoke_smul,smul_right_inj sp.ne'] at e
    rw [e,spoke_smul]
  ext ⟨p,z⟩; constructor
  · rintro ⟨ink,⟨⟨x,hx,rfl⟩,_⟩⟩
    rw [mem_closedBall_zero_iff] at hx
    obtain ⟨b,hb,t,rfl,rfl⟩ := (lines _ hx _).mp ink
    obtain ⟨j,rfl,e⟩ := spoke_code b t
    obtain ⟨i,rfl⟩ := all j hb
    refine mem_iUnion.mpr ⟨i,|t|,⟨abs_nonneg _,by rwa [ray_norm] at hx⟩,?_⟩
    exact Prod.ext (congrArg f ((axis _ _).trans e)) rfl
  intro h
  obtain ⟨i,t,ht,e⟩ := mem_iUnion.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [axis]
  have m : ‖spoke (c i) t‖ ≤ s := by rw [spoke_norm,abs_of_nonneg ht.1]; exact ht.2
  exact ⟨(lines _ m _).mpr ⟨_,hc i,signed (c i).2 t,rfl,by rw [abs_signed,abs_of_nonneg ht.1]⟩,
    ⟨mem_image_of_mem f (mem_closedBall_zero_iff.mpr m),trivial⟩⟩

theorem Diagram.Guard.Lift.disk {g : D.Guard} (h : g.Lift) (c : D.crossings)
    (hs : s ∈ Ioc (3:ℝ) 4) (a : Fringe D n ((g.disk c).land '' sphere 0 s) r 0) :
    Nonempty (Disk D h.v ((g.disk c).land '' closedBall 0 s) r) := by
  refine axes_disk hs.1 (g.disk c).emb.continuous.continuousOn (g.disk c).emb.injective.injOn a
    univ some (fun _ _ _ _ => Option.some.inj) ?_
  intro p hp u
  simp only [h.ink c p (hp.trans hs.2),mem_univ,true_and]

#print axioms Bowl.axes_disk
#print axioms Diagram.Guard.Lift.disk

end Diao
end
