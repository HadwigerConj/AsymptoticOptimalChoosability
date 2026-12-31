import AsymptoticHadwiger.CellRegionLaw
import AsymptoticHadwiger.LocalPartition
import AsymptoticHadwiger.CoinSample

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Local Coin
variable [Fintype V] [DecidableEq V] {d l : ℕ} {δ : ℝ}

structure Rules (G : SimpleGraph V) (d : ℕ) (a b δ : ℝ) where
  p : Finset V → Finset V → ℝ
  good : ∀ H, Valid univ (p H)
  take : Finset V → Finset (Finset V) → Finset V
  ok : ∀ H U, Eligible G H a b (take H U)
  keep : ∀ H, Short G d H → ∀ v ∈ H,
    1-δ ≤ prob univ (p H) (fun U => v ∈ take H U)

theorem rules (law : ∀ H, Short G d H →
    pointMass (1-δ) H ∈ attainable (Eligible G H a b) 1) :
    Nonempty (Rules G d a b δ) := by
  have one (H : Finset V) : ∃ (p : Finset V → ℝ) (g : Finset (Finset V) → Finset V),
      Valid univ p ∧ (∀ U, Eligible G H a b (g U)) ∧ (Short G d H → ∀ v ∈ H,
        1-δ ≤ prob univ p (fun U => v ∈ g U)) := by
    by_cases h : Short G d H
    · obtain ⟨μ,nn,ok,total,m⟩ := law H h
      obtain ⟨p,g,pv,k,e⟩ := Coin.sample univ μ nn (eligible_empty G H a b) ok
      refine ⟨p,g,pv,k,fun _ v hv => ?_⟩
      have t := e (fun U => flag (v ∈ U))
      rw [total,one_mul] at t
      unfold prob
      rw [t]
      have eq := m v
      rw [pointMass, if_pos hv] at eq
      rw [← eq]
      exact le_of_eq (sum_congr rfl fun I _ => by
        by_cases w : v ∈ I <;> simp [flag,w])
    exact ⟨fun _ => 0,fun _ => ∅,fun _ _ => ⟨le_rfl,zero_le_one⟩,
      fun _ => eligible_empty _ _ _ _,fun f => (h f).elim⟩
  choose p g v k e using one
  exact ⟨⟨p,v,g,k,e⟩⟩


end
end AHC.Cells
