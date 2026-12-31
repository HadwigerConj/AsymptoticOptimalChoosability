import AsymptoticHadwiger.RestorationRecord
import AsymptoticHadwiger.EarlierWeights
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}

variable {G : SimpleGraph ℕ} {U H X R : Names} {φ : ℕ → ℕ} {f level : ℝ} {w stamp : ℕ → ℝ}
  {E₀ : Images}


namespace Record

theorem start {t : ℕ} {L : ℝ} {z : ℕ → ℝ} (h : LocalBound G X E₀ m z)
    (ht : 0 < t) (hL : 2 ≤ L) (size : R.card ≤ t) :
    Record G E₀ (adjusted G R L t z) m (positive X z) ∅ id
      (E₀.filter fun J => J ⊆ positive X z) 2 stamp := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro T surv
  have leg : Legal G E₀ T := by
    refine ⟨surv.independent,?_⟩
    intro J e sub
    exact surv.avoids J (Multiset.mem_filter.mpr ⟨e,sub.trans surv.sub⟩) (by simpa)
  exact ⟨leg,(h.support surv.sub leg).1.le,fun _ => h.adjusted_sum ht hL size surv.sub leg,
    by simp⟩

variable (cert : Record G E₀ w m U A φ E f stamp)
include cert

theorem erase (off : x ∉ A) :
    Record G E₀ w m (U.erase x) A φ (eraseVertex x E) f stamp := by
  refine ⟨fun v u => cert.unassigned v (mem_erase.mp u).2,?_⟩
  intro T surv
  apply cert.bound
  refine ⟨surv.sub.trans (erase_subset _ _),surv.independent,surv.one,?_⟩
  intro J e sub
  apply surv.avoids J _ sub
  refine Multiset.mem_filter.mpr ⟨e,?_⟩
  intro b
  obtain ⟨v,k,rfl⟩ := mem_image.mp (sub b)
  obtain ⟨ne,u⟩ := mem_erase.mp (surv.sub k)
  exact ne (cert.unassigned v u off).symm

theorem available (sub : I ⊆ U) (free : ∀ v ∈ I, φ v ∉ A) (leg : Legal G E I) :
    Legal G E₀ I ∧ I.card ≤ m ∧ ∑ v ∈ I, w v ≤ f := by
  have eq : I.image φ = I := by
    simpa using image_congr (g:=id) (fun v h => cert.unassigned v (sub h) (free v h))
  have dis : Disjoint (I.image φ) A := by
    refine disjoint_left.mpr ?_
    rintro _ k
    obtain ⟨v,h,rfl⟩ := mem_image.mp k
    exact free v h
  have one : (I.image φ ∩ A).card ≤ 1 := by simp [disjoint_iff_inter_eq_empty.mp dis]
  obtain ⟨l,s,r,_⟩ := cert.bound I ⟨sub,leg.1,one,by rw [eq]; exact leg.2⟩
  exact ⟨l,s,r dis⟩
end Record
end
end AHC.Earlier
