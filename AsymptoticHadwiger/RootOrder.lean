import AsymptoticHadwiger.RootSearch
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V R : Type} {X : Finset V} {A : Finset R} {j : R} {v : V} {p : V → ℝ}
  {f : V → R → ℝ} {B ξ L : ℝ} {t : ℕ}

variable {σ : Type}

theorem Search.order [Fintype R] (q : Search σ R)
    (hd : 0 < ξ) (hs : ξ ≤ 1) (ht : 0 < t) (num : Fintype.card R = t)
    (size : 1024*(X.card:ℝ) ≤ ξ^9*(t:ℝ)^2)
    (bound : ∀ v ∈ X, ∀ j, -1 ≤ p v - f v j ∧ p v - f v j ≤ 1)
    (mean : ∀ v ∈ X, ∑ j, f v j = (t:ℝ)*p v)
    (avg : q.adequate X f p ξ t) {s : σ} (initial : q.valid univ s) :
    ∃ u, q.valid ∅ u ∧ q.gain s - 10*ξ*t ≤ q.gain u := by
  let B := ξ^8 * (t:ℝ)^3 / 64
  have pos : 0 < B := by unfold B; positivity
  have p0 := potential_start (R:=R) (f:=f) (X:=X) (p:=p) (by rw [num]; exact mean)
  rw [num] at p0
  have start : potential f p X univ ≤ B*ξ*t := by
    rw [p0]
    unfold B
    linarith only [mul_le_mul_of_nonneg_left size (sq_nonneg (t:ℝ))]
  have small : 3*B*t < (ξ^2*(t:ℝ)/2)^4 := by
    unfold B
    linarith only [show 0 < ξ^8*(t:ℝ)^4 by positivity]
  have inv : potential f p X univ + 2*B*(univ : Finset R).card ≤ 3*B*t := by
    rw [card_univ,num]
    linarith only [start,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ B*t)]
  obtain ⟨u,valid,k⟩ := q.finish hd ht pos bound avg small initial inv
  refine ⟨u,valid,le_of_mul_le_mul_left ?_ pos⟩
  rw [card_univ,num,Search.error] at k
  linarith only [start,k,mul_le_mul_of_nonneg_left (min_le_right (t:ℝ) (ξ*t)) pos.le]
end
end AHC.Earlier
