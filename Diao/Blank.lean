module

public import Diao.Sector
public import Diao.Survey

/-!
Every terminal disk admits a rigid germ. Fit it on the negative half
of a straight side of the collar, away from every seat, changing neither
the image of the disk nor its labelled rim nor any marked radius.
-/

@[expose] public section

open Function Topology Metric Filter
open Set hiding center

noncomputable section
namespace Diao.Bowl.Disk

open Rack Stamp
open Surgery (Sphere)

private theorem stripe (n : ℕ) : ∃ (W : Set ℂ) (b : ℂ → Sector n),
    IsOpen W ∧ W.Nontrivial ∧ ContinuousOn b W ∧ ∀ z ∈ W,
      z.re = (b z).2.val-4 ∧ (b z).2.val ∈ Ioo (3:ℝ) 4 ∧
      bare ((b z).1,center) = (z.im,width n) ∧ z.im < 0 ∧
      |z.im| ∈ Icc (100*dim n:ℝ) (width n/2) := by
  let S := width n
  let W := {z : ℂ | z.re ∈ Ioo (-1:ℝ) 0 ∧ z.im ∈ Ioo (-S/2) (-S/4)}
  have p : 0 < S := lt_of_lt_of_le (by norm_num) (large n)
  have neg (z : ℂ) (hz : z ∈ W) : z.im < 0 := by linarith [hz.2.2]
  have side (z : ℂ) (hz : z ∈ W) : |z.im| ∈ Icc (100*dim n:ℝ) (S/2) := by
    rw [abs_of_neg (neg z hz)]
    have h : S = 1000 * dim n := rfl
    constructor <;> linarith [hz.2.1,hz.2.2]
  let k := fun j : Label n => bare (j,center)
  let _ : Fact (0 < Belt.period n) := ⟨Belt.pos _⟩
  have emb : IsClosedEmbedding k := (continuous_bare.comp
    (continuous_id.prodMk continuous_const)).isClosedEmbedding fun _ _ h => (Prod.mk.inj (bare_inj h)).1
  let f := fun z : ℂ => (z.im,S)
  let j := invFun k ∘ f
  have eq (z) (hz : z ∈ W) : k (j z) = f z := by
    apply invFun_eq
    have mem : f z ∈ {q : Point | ‖q‖ = L (dim n) + center} := by
      change max |z.im| |S| = S + 0
      rw [abs_of_pos p,max_eq_right (by linarith [(side z hz).2]),add_zero]
    obtain ⟨l,hl⟩ := (normal_layer ⟨false,true⟩ true (n := n) 0 center).symm.subset
      (mem_image_of_mem _ mem)
    change (plain n).patch.map (l,center) = decorate (dim n) (f z) at hl
    refine ⟨l,?_⟩
    unfold k bare; rw [hl]; simp [brush,decorate,f,Slot.off (side z hz).1]
  have cj : ContinuousOn j W := emb.isEmbedding.continuousOn_iff.mpr
    ((show Continuous f from Complex.continuous_im.prodMk continuous_const).continuousOn.congr eq)
  let t (z : ℂ) := projIcc 0 4 (by norm_num : (0:ℝ) ≤ 4) (z.re+4)
  refine ⟨W,fun z => (j z,t z), (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im),?_, cj.prodMk
    (continuous_projIcc.comp (Complex.continuous_re.add continuous_const)).continuousOn,?_⟩
  · refine ⟨⟨-1/2,-S/3⟩,?_,⟨-1/3,-S/3⟩,?_,fun h => ?_⟩
    · simp only [W,mem_ofPred,mem_Ioo]; constructor <;> constructor <;> linarith
    · simp only [W,mem_ofPred,mem_Ioo]; constructor <;> constructor <;> linarith
    norm_num at h
  intro z hz
  have tr : z.re+4 ∈ Ioo (3:ℝ) 4 := by constructor <;> linarith [hz.1.1,hz.1.2]
  refine ⟨?_,?_,eq z hz,neg z hz,side z hz⟩ <;>
    dsimp only [t] <;> rw [projIcc_of_mem _ (show z.re+4 ∈ Icc (0:ℝ) 4 from
      ⟨by linarith [tr.1],tr.2.le⟩)]
  · simp
  exact tr

variable {D : Diagram} {v : Space → ℝ} {U : Set Sphere} {r : Tape}

theorem blank (a : Disk D v U r) : ∃ d : Disk D v U r, PatchAt D d.e := by
  obtain ⟨W,b,hw,⟨x,hx,y,hy,ne⟩,cb,loc⟩ := stripe a.count
  let e := a.e ∘ b
  have inj : InjOn e W := by
    intro z hz w hw h
    obtain ⟨r,s⟩ := (a.ident _ _).mp h
    obtain ⟨u,lt,v,_⟩ := loc z hz
    obtain ⟨u',_,v',_⟩ := loc w hw
    rw [s.resolve_left (by linarith [lt.1]),v'] at v
    exact Complex.ext (by rw [u,u',r]) (Prod.mk.inj v).1.symm
  have off : ∃ p ∈ W, e p ≠ D.pole := by
    by_contra! h
    exact ne (inj hx hy ((h x hx).trans (h y hy).symm))
  obtain ⟨p,hp,diff⟩ := off
  obtain ⟨T,L,c,fix,near⟩ := D.adjust hw (a.cont.comp_continuousOn cb) inj hp diff
  have fixed (z : Sphere) (hz : z ∉ e '' W) : T z = z := fix hz
  have sub : e '' W ⊆ U := by rintro _ ⟨z,_,rfl⟩; exact a.full.subset ⟨b z,rfl⟩
  have full : range (T ∘ a.e) = U := by
    rw [range_comp,a.full]
    have eq : EqOn T id Uᶜ := fix.mono (compl_subset_compl.mpr sub)
    apply compl_injective
    rw [← T.image_compl,eq.image_eq_self]
  have mark (i : Fin a.count) (t : Radius) : T (a.e (label i,t)) = a.e (label i,t) := by
    apply fixed
    rintro ⟨z,hz,h⟩
    obtain ⟨_,lt,k,neg,_⟩ := loc z hz
    have m := ((a.ident _ _).mp h).2.resolve_left (by linarith [lt.1])
    rw [m,bare_mark] at k
    have pos : 0 ≤ seat i := (Slot.bounds (pos _) (i.isLt.trans_le (pop _))).2.2.1
    exact neg.not_ge ((Prod.mk.inj k).1 ▸ pos)
  have edge (j : Label a.count) : T (a.e (j,rim)) = a.e (j,rim) := by
    apply fixed
    rintro ⟨z,hz,h⟩
    have m := (loc z hz).2.1.2
    rw [((a.ident _ _).mp h).1] at m
    exact lt_irrefl _ m
  refine ⟨{a with
    e := T ∘ a.e
    cont := T.continuous.comp a.cont
    full := full
    ident := fun x y => T.injective.eq_iff.trans (a.ident x y)
    ink := ?_
    tape := ?_},?_⟩
  · rw [a.ink]
    exact iUnion_congr fun i => congrArg range (funext fun t => Prod.ext (mark i t).symm rfl)
  · simp only [a.tape,comp_apply,edge,implies_true]
  obtain ⟨F,hF⟩ := D.local_frame L p c (width a.count)
  let q := Plane.write D.nonzero c
  let u := fun x => Plane.read D.nonzero x - c
  have tu : Tendsto u (𝓝 q) (𝓝 0) := by
    have cu : Continuous u := (Plane.continuous_read D.nonzero).sub continuous_const
    simpa [ContinuousAt,u,q,Plane.read_write] using cu.continuousAt (x := q)
  have small : ∀ᶠ x in 𝓝 q, |‖D.d‖ * height D.d x| < 1/2 := by
    refine (continuous_const.mul (continuous_height D.d)).abs.continuousAt.eventually
      (gt_mem_nhds ?_)
    norm_num [q,height,Plane.flat]
  obtain ⟨r,hr,ball⟩ := nhds_basis_closedBall.mem_iff.mp (small.and (tu.eventually near))
  refine ⟨q,r,hr,F,fun x hx => ?_⟩
  obtain ⟨le,hz,eq⟩ := ball hx
  obtain ⟨t,lt,k,_,side⟩ := loc _ hz
  rw [hF]
  refine ⟨le.le,rfl,side,_,_,lt.1.le,t,k,?_⟩
  change D.upper x = T (e (p + L (u x)))
  rw [eq,show c + u x = Plane.read D.nonzero x by unfold u; abel,D.sky_read]

#print axioms blank

end Diao.Bowl.Disk
end
