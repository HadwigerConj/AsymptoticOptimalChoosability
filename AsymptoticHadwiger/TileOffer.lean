import AsymptoticHadwiger.TileTrial
import AsymptoticHadwiger.Prepared
import AsymptoticHadwiger.CoinTicketMoment

namespace AHC.Cells.Prepared
open Finset Real Coin Tiling
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  {S U W : Finset V} {d m t : ℕ} {a b c θ ξ N ε : ℝ} {r : V → ℝ}
  (P : Prepared F d a b ε t) {v : V}

/-- The choices for a single colour in a single part. -/
abbrev Offer (G : SimpleGraph V) (S : Finset V) (m : ℕ) (r : V → ℝ) :=
  ∀ j, (P.tiles j).Sampling G S m r

theorem offer (dist : ∀ j, ∀ x ∈ S ∩ P.vertices j,
    Distribution G m (S ∩ (P.tiles j).cell x) r) : Nonempty (P.Offer G S m r) := by
  exact ⟨fun j => Classical.choice ((P.tiles j).sampling (dist j))⟩

variable {P} (Q : P.Offer G S m r)

def laws (j : Fin t) := (Q j).draw.law

def samples (j : Fin t) := (Q j).finalSet

def gain (ε ξ : ℝ) (r : V → ℝ) (S : Finset V) (v : V) :=
  if v ∈ S then ξ*(1-2*ξ)*(1-ε)*r v else 0

theorem legal (compat : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → F.Adj x y)
    (x : Ticket (Bits V) t) :
    selected (samples Q) x ⊆ S ∧ G.IsIndepSet ↑(selected (samples Q) x) := by
  rcases x with _|⟨j,A⟩
  · simp [selected,SimpleGraph.IsIndepSet]
  exact ⟨(Q j).below A,(Q j).independent_set compat A⟩

omit [Fintype V] in
theorem frequent (x : V) :
    (1-ε)*t ≤ ((univ.filter fun j => x ∈ P.vertices j).card:ℝ) := by
  have e : ((univ.filter fun j => x ∈ P.vertices j).card:ℝ) +
      (Records.count univ (fun j => x ∉ P.vertices j):ℝ) = t := by
    have r := sum_filter_add_sum_filter_not (univ : Finset (Fin t))
      (fun j => x ∈ P.vertices j) (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at r
    unfold Records.count
    convert r using 2
    congr 1
    apply congrArg Finset.card
    ext
    simp
  linarith only [e,P.failures x]

theorem gain_bound (pos : 0 ≤ ξ) (tiny : 2*ξ ≤ 1)
    (nn : ∀ v ∈ S, 0 ≤ r v) (ht : 0 < t) (v : V) :
    gain ε ξ r S v ≤
      ξ/(t:ℝ) * ∑ j, (1-2*ξ)*chance univ (laws Q j) (Q j).raw v := by
  by_cases h : v ∈ S
  · simp only [gain,if_true,laws,Sampling.raw_prob,mem_inter,h,true_and,mul_ite,mul_zero,
      ← sum_filter,sum_const,nsmul_eq_mul]
    have z := nn v h
    have e : 0 ≤ 1-2*ξ := by linarith only [tiny]
    have tp : (0:ℝ) < t := by exact_mod_cast ht
    rw [div_mul_eq_mul_div,le_div_iff₀ tp]
    linarith only [mul_le_mul_of_nonneg_left (P.frequent v)
      (show 0 ≤ ξ*(1-2*ξ)*r v by positivity)]
  simp [gain,h,laws,Sampling.raw_prob]

end
end AHC.Cells.Prepared
