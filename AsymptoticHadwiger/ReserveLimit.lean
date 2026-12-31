import AsymptoticHadwiger.MinorOrder
import AsymptoticHadwiger.CountReserves

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι R : Type} {D : Finset ι} {S U X : Finset V}
  {G J : SimpleGraph V} {k t n : ℕ} {σ ξ γ C ε : ℝ}
open Records
variable [DecidableEq V] {B : Finset V} {N : V → Finset V} {M : Finset (Finset V)}

open Real Filter

/-- Apply the counting lemma directly to a graph of star edges.
Its order is constructed inside the proof from the excluded minor. -/
theorem reserve_bound (hs : 0 < σ) (low : 0 < γ) (high : γ < 1)
    (hk : 2 ≤ k) (pe : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V]
      {G J : SimpleGraph V} {U B : Finset V} {P : V → Set V} {N : V → Finset V},
      HadAtMost G t → Represents G J U P → History U B N k t γ σ →
      (∀ x ∈ B, Dense J (N x) t γ) → (B.card:ℝ) ≤ (t:ℝ)^ε*U.card := by
  filter_upwards [eventually_gt_atTop (0:ℕ),log_times.eventually_ge_atTop 1,
    surviving_reserves hs low high hk (show (0:ℝ) < 168 by norm_num) pe] with t ht hl count
  intro V _ _ G J U B P N minor model history stable
  obtain ⟨rank,inj,out⟩ := model.order minor ht
  exact count history rank inj
    (fun v m => (Nat.cast_le.mpr (out v m)).trans (limit_estimate ht hl)) stable
end
end AHC.Levels
