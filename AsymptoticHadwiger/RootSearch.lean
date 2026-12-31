import AsymptoticHadwiger.ChooseRoot
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V R : Type} {X : Finset V} {A : Finset R} {j : R} {v : V} {p : V → ℝ}
  {f : V → R → ℝ} {B ξ L : ℝ} {t : ℕ}

variable {σ : Type}

/-- The state records the choices made so far. A step earns the
selected weight minus the target at that position. -/
structure Search (σ R : Type) where
  valid : Finset R → σ → Prop
  next : Finset R → σ → R → σ
  gain : σ → ℝ
  target : Finset R → σ → ℝ
  reward : Finset R → σ → R → ℝ
  step : ∀ A s, valid A s → ∀ j ∈ A, valid (A.erase j) (next A s j) ∧
    gain s + reward A s j - target A s ≤ gain (next A s j)
  range : ∀ A s, valid A s → target A s ≤ 3 ∧ ∀ j ∈ A, 0 ≤ reward A s j ∧ reward A s j ≤ 2

namespace Search
variable (q : Search σ R)

/-- For a short suffix we charge the whole target to the error.
At earlier positions only the neighbourhood discrepancies matter. -/
def error (ξ : ℝ) (t n : ℕ) := 6*ξ*n + 3*min (n:ℝ) (ξ*t)

def adequate (X : Finset V) (f : V → R → ℝ) (p : V → ℝ) (ξ : ℝ) (t : ℕ) :=
  ∀ A s, q.valid A s → ξ*t ≤ (A.card:ℝ) →
    (∀ v ∈ X, |deviation f p A v| < ξ^2*t/2) →
    A.card * (q.target A s - 6*ξ) ≤ ∑ j ∈ A, q.reward A s j

theorem step_target (hd : 0 < ξ) (avg : q.adequate X f p ξ t)
    {s : σ} (h : q.valid A s) (near : ∀ v ∈ X, |deviation f p A v| < ξ^2*t/2) :
    ∃ u : ℝ, 0 ≤ u ∧ A.card * u ≤ ∑ j ∈ A, q.reward A s j ∧
      ∀ j ∈ A, q.target A s + error ξ t (A.erase j).card ≤ u + error ξ t A.card := by
  have positive : 0 ≤ ∑ j ∈ A, q.reward A s j := sum_nonneg fun j m => ((q.range A s h).2 j m).1
  by_cases big : ξ*t ≤ (A.card:ℝ)
  · refine ⟨max 0 (q.target A s-6*ξ),le_max_left _ _,?_,?_⟩
    · rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _),mul_zero]
      exact max_le positive (avg A s h big near)
    intro j m
    have n : 1 ≤ A.card := card_pos.mpr ⟨j,m⟩
    unfold error
    rw [card_erase_of_mem m,Nat.cast_sub n,Nat.cast_one,min_eq_right big]
    linarith only [le_max_right (0:ℝ) (q.target A s-6*ξ),min_le_right (A.card-1:ℝ) (ξ*t)]
  refine ⟨0,le_rfl,by rwa [mul_zero],?_⟩
  intro j m
  have n : 1 ≤ A.card := card_pos.mpr ⟨j,m⟩
  unfold error
  rw [card_erase_of_mem m,Nat.cast_sub n,Nat.cast_one,min_eq_left (le_of_not_ge big)]
  linarith only [hd,(q.range A s h).1,min_le_left (A.card-1:ℝ) (ξ*t)]

theorem finish (hd : 0 < ξ) (ht : 0 < t) (pos : 0 < B)
    (bound : ∀ v ∈ X, ∀ j, -1 ≤ p v - f v j ∧ p v - f v j ≤ 1)
    (avg : q.adequate X f p ξ t) {C : ℝ} (small : C < (ξ^2*t/2)^4)
    {s : σ} (h : q.valid A s) (inv : potential f p X A + 2*B*A.card ≤ C) :
    ∃ u, q.valid ∅ u ∧ B*(q.gain s - error ξ t A.card) - potential f p X A ≤ B*q.gain u := by
  induction A using Finset.strongInductionOn generalizing s with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ne
    · refine ⟨s,h,?_⟩
      have p0 : 0 ≤ ξ*t := by positivity
      rw [error,card_empty,Nat.cast_zero,min_eq_left p0]
      linarith only [potential_nonneg f p X ∅]
    have near (v) (m : v ∈ X) := deviation_limit (p:=p) (f:=f) (A:=A) m
      (by positivity : 0 < ξ^2*t/2)
      (lt_of_le_of_lt ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*B*A.card)).trans inv) small)
    obtain ⟨target,a,b,c⟩ := q.step_target hd avg h near
    obtain ⟨j,m,newInv,est⟩ := choose_bounded ne (fun v r j _ => bound v r j) pos b
      (fun j m => ((q.range A s h).2 j m).2) a inv
    obtain ⟨u,g,l⟩ := ih _ (erase_ssubset m) (q.step A s h j m).1 newInv
    refine ⟨u,g,?_⟩
    linarith only [l,est,mul_le_mul_of_nonneg_left (c j m) pos.le,
      mul_le_mul_of_nonneg_left (q.step A s h j m).2 pos.le]
end Search
end
end AHC.Earlier
