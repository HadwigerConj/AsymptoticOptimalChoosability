import AsymptoticHadwiger.RecordDeletion
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}

variable {G : SimpleGraph ℕ} {U H X R : Names} {φ : ℕ → ℕ} {f level : ℝ} {w stamp : ℕ → ℝ}
  {E₀ : Images}


def Permitted (G : SimpleGraph ℕ) (q s : ℝ) (E : Images) (I : Names) :=
  Legal G E I ∧ ∀ T ⊆ I, 2 ≤ T.card → degree q E T < price q T * s^(2*T.card)

def failures (W : Names) (m : ℕ) (q s : ℝ) (E : Images) :=
  W.powerset.filter fun T => 2 ≤ T.card ∧ T.card ≤ m ∧ price q T * s^(2*T.card) ≤ degree q E T

theorem mem_failures : J ∈ failures W m q s E ↔
    J ⊆ W ∧ 2 ≤ J.card ∧ J.card ≤ m ∧ price q J * s^(2*J.card) ≤ degree q E J := by
  simp [failures]

theorem Record.lower (cert : Record G E₀ w m U A φ E f stamp)
    (available : ∀ v ∈ U, φ v ∉ A → v ∈ W)
    (failed : ∀ I ⊆ W, Permitted G q s E I → ∑ v ∈ I, w v < level) :
    Record G E₀ w m U A φ (E + (failures W m q s E).val) level stamp := by
  refine ⟨cert.unassigned,?_⟩
  intro T surv
  have avoids : ∀ J ∈ E, ¬J ⊆ T.image φ :=
    fun J e => surv.avoids J (Multiset.mem_add.mpr (.inl e))
  obtain ⟨leg,size,_,grp⟩ := cert.bound T ⟨surv.sub,surv.independent,surv.one,avoids⟩
  refine ⟨leg,size,?_,grp⟩
  intro dis
  have free (v) (h : v ∈ T) := disjoint_left.mp dis (mem_image_of_mem φ h)
  have sub : T ⊆ W := fun v h => available v (surv.sub h) (free v h)
  have eq : T.image φ = T := by
    simpa using image_congr (g:=id) (fun v h => cert.unassigned v (surv.sub h) (free v h))
  apply le_of_lt (failed T sub _)
  refine ⟨⟨surv.independent,by rwa [eq] at avoids⟩,?_⟩
  intro J j len
  by_contra! bad
  have e : J ∈ failures W m q s E :=
    mem_failures.mpr ⟨j.trans sub,len,(card_le_card j).trans size,bad⟩
  exact surv.avoids J (Multiset.mem_add.mpr (.inr e)) (eq.symm ▸ j)
end
end AHC.Earlier
