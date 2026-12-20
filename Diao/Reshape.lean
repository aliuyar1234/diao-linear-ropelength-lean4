module

public import Diao.Repaint

/-! Changing the aperture relative to the outer rim and all real
spokes, with no minimum number of marks. -/

@[expose] public section

open Set Function Topology Metric

noncomputable section
namespace Diao.Paint.Radial
open Plot (Phase DialSquare)
open Surgery (Sphere)
open Division (M hub P band two)

variable {k : ℂ → Sphere} {R : ℝ} {A B : Set Sphere} {Z T : Set Phase}

def segment (k : ℂ → Sphere) (R : ℝ) (z : Phase) := (fun t => point k t z) '' Icc 0 R

lemma Contacts.visible (c : Contacts k R A T) (emb : IsOpenEmbedding k) (d : Aperture k R A)
    {z} (m : z ∈ T) (a : Single k A z) :
    segment k R z \ interior A = (fun s => c.route (s,z)) '' band := by
  have e : (fun s => c.route (s,z)) = (fun t => point k t z) ∘ c.rise z := funext (c.spoke m)
  rw [e,image_comp,c.along]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨t,h,rfl⟩,n⟩
    exact ⟨t,⟨le_of_not_gt fun l => n (d.before emb a (c.meets z) h.1 l),h.2⟩,rfl⟩
  rintro _ ⟨t,h,rfl⟩
  refine ⟨⟨t,⟨(c.good z).1.le.trans h.1,h.2⟩,rfl⟩,?_⟩
  rcases h.1.eq_or_lt with rfl|l
  · exact (c.meets z).2
  exact fun j => c.after _ _ l (interior_subset j)

theorem reshape (emb : IsOpenEmbedding k) (h : 0 < R) (a : Aperture k R A) (b : Aperture k R B)
    (fin : Z.Finite) (single : ∀ z ∈ Z, Single k A z ∧ Single k B z) :
    ∃ H : Sphere ≃ₜ Sphere, EqOn H id (interior (disk k R))ᶜ ∧ H '' A = B ∧
      ∀ z ∈ Z, H '' (segment k R z \ interior A) = segment k R z \ interior B := by
  obtain ⟨T,ft,inc,size⟩ := exists_superset_ncard_eq fin (le_max_left _ 3)
  have many : 3 ≤ T.ncard := by omega
  have solo (l : 3 < T.ncard) (z) (m : z ∈ T) : Single k A z ∧ Single k B z :=
    single z ((eq_of_subset_of_ncard_le inc (by omega) ft).symm.subset m)
  obtain ⟨p⟩ := a.contacts emb h ft (fun l z m => (solo l z m).1)
  obtain ⟨q⟩ := b.contacts emb h ft (fun l z m => (solo l z m).2)
  obtain ⟨u⟩ := Plot.square_angle
  obtain ⟨f,cf,i,full,fa,pf⟩ := p.paint u emb h a ft many
  obtain ⟨g,cg,j,onto,gb,qg⟩ := q.paint u emb h b ft many
  have fixed (x) (hx : x ∈ M) (v : f x ∈ frontier (f '' M)) : g x = f x := by
    have rim := (Paint.inside (isCompact_closedBall _ _) cf i).2
    have m := (i.mem_image_iff isClosed_closedBall.frontier_subset hx).mp (rim.symm.subset v)
    obtain ⟨z,rfl⟩ := (Contacts.frame u two_pos).subset m
    have w : ((2:ℝ),z) ∈ Contacts.loops T := ⟨two,.inr (.inl rfl)⟩
    rw [qg _ _ w,pf _ _ w,p.outer,q.outer]
  obtain ⟨H,fix,eq⟩ := replace (isCompact_closedBall _ _) cf i cg j (onto.trans full.symm) fixed
  rw [full] at fix
  refine ⟨H,fix,?_,fun z m => ?_⟩
  · have fit : EqOn (H ∘ f) g hub := fun _ v => eq _ (closedBall_subset_closedBall (by norm_num) v)
    rw [← fa,← gb,← image_comp,fit.image_eq]
  rw [p.visible emb a (inc m) (single z m).1,q.visible emb b (inc m) (single z m).2,← image_comp]
  refine EqOn.image_eq fun s hs => ?_
  have v : (s,z) ∈ Contacts.loops T := ⟨hs,.inr (.inr (inc m))⟩
  have n := Division.part u ((Division.net_iff u hs).mpr (Or.inr (.inr (inc m))))
  dsimp only [comp_apply]; rw [← pf _ _ v,← qg _ _ v,eq _ n]

#print axioms reshape

end Diao.Paint.Radial
end
