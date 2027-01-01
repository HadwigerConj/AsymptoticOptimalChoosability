import AsymptoticHadwiger.ErrorCalibration
import AsymptoticHadwiger.StateReduction

/-! Finite precision in the weighted argument, with the surplus divided
between comparison of scores and the extremal state. -/
namespace AHC.Quantitative
open State Filter Finset
noncomputable section

def MassBound (x κ : ℝ) (t : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (E : Multiset (Finset V)), Input t (alpha x) G A E →
    ∃ μ, Cover G A E (2+1/x) μ ∧ (∑ I, μ I) ≤ (1+κ)*t

theorem mass_of_value {x κ : ℝ} {t : ℕ} (hd : 0 < 1/x) (hs : 1/x ≤ 0.01)
    (he : 0 < κ/2) (rates : WeightRates (1/x) (κ/2) (pure t))
    (ht : 1 < (t:ℝ))
    (bound : let p := paperParams (1/x) hd t ht
      ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data),
        (U.card:ℝ) ≤ 2*(t:ℝ)^(1+alpha x) → Extremal p F U d → value p d ≤ (1+κ/2)*t) :
    MassBound x κ t := by
  have tp := zero_lt_one.trans ht
  have ep : 0 < κ := by linarith
  have pos : 0 < 2+1/x := by positivity
  obtain ⟨small,tau,loss⟩ := (eventually_pure.mp
    (initial_rates_of_rates hd hs he rates)) ht
  intro V _ _ G A E input
  apply (cover_iff_dual (fun J hj => (input.sizes J hj).1) pos (by positivity)).mpr
  intro w dual
  cases isEmpty_or_nonempty V with
  | inl empty =>
    rw [show A = ∅ from Subsingleton.elim _ _]
    simpa [objective] using (mul_nonneg pos.le (show 0 ≤ (1+κ)*(t:ℝ) by positivity))
  | inr ne =>
    obtain ⟨n,e,ext,comp⟩ := (Numbering.make V).comparison hd ht input dual small tau
    have z := comp.trans (add_le_add (bound _ _ _ n ext) loss)
    apply (div_le_iff₀' pos).mp
    exact z.trans (by apply le_of_eq; ring)

/-- The threshold for the matching law is absolute. -/
theorem matching_large : ∀ᶠ x : ℝ in atTop, ∀ t : ℕ, tower 3 (x^1000) ≤ t →
    Matching.Rounds t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp Matching.rounds_eventually
  filter_upwards [eventually_ge_atTop (N:ℝ),eventually_ge_atTop (1:ℝ)] with x a b
  intro t large
  have h : (N:ℝ) ≤ t :=
    a.trans ((le_self_pow₀ b (by decide : (1000:ℕ) ≠ 0)).trans ((bottom _ _).trans large))
  exact @hN t (Nat.cast_le.mp h)

/-- The local dual inequality at a single t, with the root coefficient two. -/
def LocalDual (x : ℝ) (t : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (E : Multiset (Finset V)), Input t (alpha x) G A E →
    ∀ w, Dual G E w → objective A 2 w ≤ coeff x*t

theorem MassBound.dual {x : ℝ} {t : ℕ} (m : MassBound x (kappa x) t)
    (hx : 1200 ≤ x) : LocalDual x t := by
  intro V _ _ G A E i w hw
  obtain ⟨μ,c,b⟩ := m V G A E i
  exact weighted_input hx c b hw

end
end AHC.Quantitative
