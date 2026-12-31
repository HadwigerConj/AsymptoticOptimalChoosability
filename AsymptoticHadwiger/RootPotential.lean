import AsymptoticHadwiger.RootAverage
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V R : Type} {X : Finset V} {A : Finset R} {j : R} {v : V} {p : V → ℝ}
  {f : V → R → ℝ} {B ξ L : ℝ} {t : ℕ}

/-- A fourth moment estimate for a single step without replacement.
The term linear in the increment will have nonpositive sum. -/
theorem fourth_step {a x n : ℝ} (hn : 1 ≤ n) (lower : -1 ≤ x) (upper : x ≤ 1) :
    ((a+x)^2+4*(n-1))^2 ≤ (a^2+4*n)^2 + 4*a*(a^2+4*(n-1))*x := by
  have x2 : x^2 ≤ 1 := by nlinarith
  have x4 : x^4 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr x2) (sq_nonneg x)]
  have mix : 4*a*x^3 ≤ 2*a^2 + 2 := by
    have x6 := mul_le_mul_of_nonneg_right x4 (sq_nonneg x)
    nlinarith only [x6,x2,sq_nonneg (a-x^3)]
  linarith only [hn,x4,mix,mul_le_mul_of_nonneg_left x2 (sq_nonneg a),
    mul_le_mul_of_nonneg_left x2 (sub_nonneg.mpr hn)]

def deviation (f : V → R → ℝ) (p : V → ℝ) (A : Finset R) (v : V) :=
  ∑ j ∈ A, (f v j - p v)

def potential (f : V → R → ℝ) (p : V → ℝ) (X : Finset V) (A : Finset R) :=
  ∑ v ∈ X, (deviation f p A v ^ 2 + 4*A.card)^2

theorem potential_nonneg (f : V → R → ℝ) (p : V → ℝ) (X : Finset V) (A : Finset R) :
    0 ≤ potential f p X A := sum_nonneg fun _ _ => sq_nonneg _

theorem fourth_average (bound : ∀ j ∈ A, -1 ≤ p v - f v j ∧ p v - f v j ≤ 1) :
    (∑ j ∈ A, (deviation f p (A.erase j) v ^ 2 + 4*(A.erase j).card)^2) ≤
      ∑ _j ∈ A, (deviation f p A v ^ 2 + 4*A.card)^2 := by
  let d := deviation f p A v
  let c := 4*d*(d^2+4*(A.card-1:ℝ))
  have key (j) (m : j ∈ A) :
      (deviation f p (A.erase j) v ^ 2 + 4*(A.erase j).card)^2 ≤
      (d^2+4*A.card)^2 + c*(p v - f v j) := by
    have n : 1 ≤ A.card := card_pos.mpr ⟨j,m⟩
    have e : deviation f p (A.erase j) v = d + (p v - f v j) := by
      unfold d deviation
      rw [sum_erase_eq_sub m]
      ring
    rw [e,card_erase_of_mem m,Nat.cast_sub n,Nat.cast_one]
    exact fourth_step (by exact_mod_cast n) (bound j m).1 (bound j m).2
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have e : ∑ j ∈ A, (p v - f v j) = -d := by
    unfold d deviation
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  apply add_le_of_nonpos_right
  by_cases empty : A = ∅
  · simp [d,empty,deviation]
  have n : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  unfold c
  have u : 0 ≤ d^2+4*(A.card-1:ℝ) := by nlinarith
  linarith only [mul_nonneg (sq_nonneg d) u]

theorem potential_average (bound : ∀ v ∈ X, ∀ j ∈ A, -1 ≤ p v - f v j ∧ p v - f v j ≤ 1) :
    ∑ j ∈ A, potential f p X (A.erase j) ≤ ∑ _j ∈ A, potential f p X A := by
  unfold potential
  rw [sum_comm,sum_comm (s:=A) (t:=X)]
  exact sum_le_sum fun v m => fourth_average (bound v m)
end
end AHC.Earlier
