import AsymptoticHadwiger.TwinCount
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)

/-- Fix one copy and one vertex of a row for at least z^950 candidates. -/
theorem many_candidates (c' : ReturnCopy p d z δ L C J G cost)
    (big : 3000 ≤ z) (sz : (d.O.card:ℝ) ≤ z^1001) (tr : c.Transfer c')
    (same : c.Matches c') (large : z^970 ≤ (B.card:ℝ))
    (pairs : ∀ v ∈ B, c.candidate v ∧ c'.candidate v ∧ c.ManyRows c' v) :
    ∃ r : ReturnCopy p d z δ L C J G cost, (r = c ∨ r = c') ∧
      ∃ w ∈ d.O, z^950 ≤ ((r.candidatesAt B w).card:ℝ) := by
  have lo : 0 < z := by linarith only [big]
  have h : (B.card:ℝ)*z^990 ≤
      (∑ v ∈ B, ((c.hits v).card:ℝ)) + ∑ v ∈ B, ((c'.hits v).card:ℝ) := by
    rw [← sum_add_distrib,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro v m
    obtain ⟨p,q,r⟩ := pairs v m
    exact (c.hit_count c' tr same p q r).le
  by_contra! bad
  have bound (r : ReturnCopy p d z δ L C J G cost) (m : r = c ∨ r = c') :
      ∑ v ∈ B, ((r.hits v).card:ℝ) ≤ z^(1001+950) := by
    rw [r.switch,pow_add]
    have a := sum_le_sum (s:=d.O) (fun w t => (bad r m w t).le)
    rw [sum_const,nsmul_eq_mul] at a
    exact a.trans (mul_le_mul_of_nonneg_right sz (by positivity))
  have le := (mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ z^990)).trans
    (h.trans (add_le_add (bound c (.inl rfl)) (bound c' (.inr rfl))))
  have two : 2 < z^9 := lt_of_lt_of_le (by linarith only [big] : 2 < z)
    (le_self_pow₀ (by linarith only [big]) (by decide))
  rw [← pow_add,show 970+990 = 9+(1001+950) by decide,pow_add z 9,← two_mul] at le
  exact (mul_lt_mul_of_pos_right two (by positivity : 0 < z^(1001+950))).not_ge le

end ReturnCopy
end
end AHC.State.Sample
