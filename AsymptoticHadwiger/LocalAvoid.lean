import AsymptoticHadwiger.LocalBudget
import AsymptoticHadwiger.CoinDraw

namespace AHC.Local
open Finset Coin Cells Real
noncomputable section
open scoped Classical
variable {V ι β : Type} [Fintype V] [DecidableEq V] [DecidableEq ι] {F : SimpleGraph V}
  {r n : ℕ} {D ε : ℝ} {I : Finset ι} {p : ι → ℝ} {f : ι → Finset V}
  {E : Finset ι → V → Prop} {L : V → Finset β} {A : Finset β}

variable [Fintype β] [DecidableEq β] {μ : V → β → ℝ} {R : V → β → Prop}

theorem avoid (D₀ : Draw μ R) (bad : V → (V → β) → Prop)
    (deg : Bounded F univ D) (d : 0 ≤ D)
    (h : ∀ x z z', (∀ y ∈ ball F r x, z y = z' y) → bad x z = bad x z')
    (rare : ∀ x, prob univ D₀.law (fun S => bad x (fun y => D₀.pick y S)) ≤ exp (-ε))
    (large : log 4 + ((r+r:ℕ):ℝ)*log (1+D) ≤ ε) :
    ∃ z : V → β, (∀ x, R x (z x)) ∧ ∀ x, ¬bad x z := by
  let κ := 2*exp (-ε)
  have nn : 0 ≤ κ := by unfold κ; positivity
  have a : (1+D)^(r+r)*κ ≤ 1/2 := by
    have e : log (4 * (1+D)^(r+r) * exp (-ε)) ≤ log 1 := by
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
  let B (x : V) (S : Finset (V × β)) := bad x (fun y => D₀.pick y S)
  let J (x : V) := ball F r x ×ˢ (univ : Finset β)
  have sp : Sparsity univ D₀.law B J (ball F (r+r)) κ := by
    refine ⟨D₀.valid,nn,small,fun _ => subset_univ _,?_,?_,?_,?_⟩
    · intro x S T s t e
      apply h
      intro y m
      exact D₀.reads y S T s t (fun i w => e _ (Copies.sub m (Subset.rfl) w))
    · intro x y n
      apply disjoint_left.mpr
      intro i b c
      have l := mem_ball.mp (mem_product.mp b).1
      have w := mem_ball.mp (mem_product.mp c).1
      exact n (mem_ball.mpr (l.add w.symm))
    · exact fun x => (mul_le_mul_of_nonneg_right (ball_size deg d _ _) nn).trans a
    intro x
    exact (rare x).trans (by unfold κ; linarith)
  obtain ⟨S,_,m⟩ := sp.local_lemma
  exact ⟨fun y => D₀.pick y S,fun y => D₀.allowed y S,m⟩

end
end AHC.Local
