import AsymptoticHadwiger.LocalTests

namespace AHC.Local
open Finset Coin Cells Real
noncomputable section
open scoped Classical
variable {V ι β : Type} [Fintype V] [DecidableEq V] [DecidableEq ι] {F : SimpleGraph V}
  {r n : ℕ} {D ε : ℝ} {I : Finset ι} {p : ι → ℝ} {f : ι → Finset V}
  {E : Finset ι → V → Prop} {L : V → Finset β} {A : Finset β}

/-- The degree and distance bounds enter only through the logarithm
of an upper bound on the number of nearby vertices. -/
theorem concentrate (deg : Bounded F univ D) (d : 0 ≤ D)
    (v : Valid I p) (ne : ∀ i ∈ I, (f i).Nonempty)
    (h : Determined F r I f E) (keep : ∀ x, 1-ε/2 ≤ prob I p (fun S => E S x))
    (lists : ∀ x, L x ⊆ A) (size : ∀ x, (L x).card = n)
    (large : log 4 + ((r+r:ℕ):ℝ)*log (1+D) ≤ ε*n/8) :
    ∃ S : β → Finset ι, (∀ j, S j ⊆ I) ∧
      ∀ x, (Records.count (L x) (fun j => ¬E (S j) x):ℝ) ≤ ε*n := by
  let κ := 2*exp (-(ε*n)/8)
  have nn : 0 ≤ κ := by unfold κ; positivity
  have a : (1+D)^(r+r)*κ ≤ 1/2 := by
    have e : log (4 * (1+D)^(r+r) * exp (-(ε*n)/8)) ≤ log 1 := by
      rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
        log_pow,log_exp,log_one]
      linarith only [large]
    have b := (log_le_log_iff (by positivity) zero_lt_one).mp e
    unfold κ
    linarith only [b]
  have small : κ < 1 := by
    have b := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := r+r)
      (le_add_of_nonneg_right d : 1 ≤ 1+D)) nn
    linarith only [a,b]
  have few (x : V) : ((ball F (r+r) x).card:ℝ)*κ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (ball_size deg d _ _) nn).trans a
  obtain ⟨S,s,t⟩ := Copies.simultaneous v lists
    (fun x => show scope F r I f x ⊆ I from filter_subset _ _) h.reads
    (scope_apart ne) nn small few (fun x => failed_prob v (keep x))
    (fun x => by rw [size x]; unfold κ; linarith)
  refine ⟨S,s,fun x => ?_⟩
  have z := t x
  rw [count_flags _ (fun j => ¬E (S j) x),size x] at z
  exact z

end
end AHC.Local
