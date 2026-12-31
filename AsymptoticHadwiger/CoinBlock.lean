import AsymptoticHadwiger.CoinDraw

namespace AHC.Coin
open Finset Real
noncomputable section
open scoped Classical
variable {α β γ V : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}

/-- Average over one block of independent coins while keeping an
outcome on a disjoint block fixed. -/
theorem average_block [Fintype γ] {X : Finset α → β} {Y : Finset α → γ}
    (a : Reads I J X) (b : Reads I K Y) (h : J ⊆ I) (d : Disjoint J K)
    (p : α → ℝ) (f : β → γ → ℝ) :
    avg I p (fun S => f (X S) (Y S)) =
      avg I p (fun S => avg I p (fun T => f (X T) (Y S))) := by
  let g (S : Finset α) (y : γ) := flag (Y S = y)
  have e (T S : Finset α) :
      f (X T) (Y S) = ∑ y, f (X T) y * g S y := by simp [g,flag]
  calc
    _ = avg I p (fun S => ∑ y, f (X S) y * g S y) :=
      avg_eq (fun _ _ => rfl) fun S _ => e S S
    _ = ∑ y, avg I p (fun T => f (X T) y) * avg I p (fun S => g S y) := by
      rw [avg_sum]
      exact sum_congr rfl fun y _ => avg_independent p h (a.comp (fun z => f z y))
        (b.comp (fun u => flag (u = y))) d
    _ = avg I p (fun S => ∑ y, avg I p (fun T => f (X T) y) * g S y) := by
      rw [avg_sum]
      simp only [avg_mul]
    _ = _ := by
      apply avg_eq (fun _ _ => rfl)
      intro S _
      simp [g,flag]

end
end AHC.Coin
