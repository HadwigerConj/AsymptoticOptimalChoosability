import AsymptoticHadwiger.LocalClusters
import AsymptoticHadwiger.CellRootSelection
import AsymptoticHadwiger.LevelEstimates

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G J : SimpleGraph V} {P : V → Set V}
  {X D L S U : Finset V} {t n k : ℕ} {r ξ : ℝ} {x y : V}

open Cells Local
variable [DecidableEq V] {H Y T : Finset V} {q a b : ℝ} {d : ℕ}

open Filter Real
theorem root_budget {K : ℝ} (p : 0 < K) (a : 0 < r) (b : ξ ≤ 1) (nn : 0 ≤ ξ) :
    ∀ᶠ t : ℕ in atTop, ∀ d : ℕ, (d:ℝ) ≤ K*log t →
      let q := (t:ℝ)^(1-r/10)
      q + (d+1:ℝ)*((1+ξ)*t+q) ≤ (t:ℝ)^(r/5)*q := by
  filter_upwards [Records.log_times.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ),
    log_gap (by positivity : 0 < 4+3*K) zero_lt_one
      (show (1:ℝ) < 1+r/10 by linarith only [a])] with t big ht g
  intro d l q
  have one : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have tp := zero_lt_one.trans_le one
  have small : q ≤ (t:ℝ) :=
    (rpow_le_rpow_of_exponent_le one
      (show 1-r/10 ≤ (1:ℝ) by linarith only [a])).trans (rpow_one _).le
  have eq : (t:ℝ)^(r/5)*q = (t:ℝ)^(1+r/10) := by
    unfold q
    rw [← rpow_add tp]
    ring_nf
  rw [eq]
  rw [rpow_one,one_mul] at g
  have bound : (1+ξ)*t+q ≤ 3*t := by
    linarith only [small,mul_le_mul_of_nonneg_right b tp.le]
  have cost := mul_le_mul (add_le_add l (by exact big : 1 ≤ log (t:ℝ))) bound
    (by unfold q; positivity) (by have h := log_natCast_nonneg t; positivity)
  linarith only [small,cost,g,mul_le_mul_of_nonneg_left
    (show 1 ≤ log (t:ℝ) from big) tp.le]

theorem paths_to_ball {F : SimpleGraph V} (sub : F ≤ G) (x : V) (d : ℕ) [Fintype V] :
    ∀ y ∈ ball F d x, ∃ T ⊆ ball F d x, y ∈ T ∧ T.card ≤ d+1 ∧ Rooted G x T := by
  intro y m
  obtain ⟨n,l,s⟩ := (mem_ball.mp m).steps (U := ↑(ball F d x))
    (fun _ c => mem_ball.mpr c)
  obtain ⟨T,i,h,b,r⟩ := path_set s m
  refine ⟨T,i,h,b.trans (Nat.succ_le_succ l),?_⟩
  have lift {u v : V} {k : ℕ} (p : Steps F (↑T : Set V) k u v) :
      Steps G (↑T : Set V) k u v := by
    induction p with
    | nil => exact .nil
    | cons a e _ ih => exact .cons a (sub e) ih
  intro z w
  obtain ⟨k,p⟩ := r z w
  exact ⟨k,lift p⟩

end
end AHC.Levels
