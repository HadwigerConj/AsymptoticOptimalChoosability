import AsymptoticHadwiger.ActivationLists
import AsymptoticHadwiger.ActivationStep

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

variable [DecidableEq C] {s : C × Finset V → ℕ} {z : C × Finset V → u.Move}
  {f g : V → C}

/-- All vertices scheduled at times at least p have been coloured.
The state records any remaining prohibition on reusing their colours. -/
structure History (p : ℕ) (s : C × Finset V → ℕ) (f : V → C) : Prop where
  bound : ∀ k, s k ≤ u.maxB
  member : ∀ x, p ≤ P.date x → f x ∈ lists x
  padded : ∀ x, p ≤ P.date x → P.fits x (f x)
  different : ∀ x y, p ≤ P.date x → p ≤ P.date y → G.Adj x y → f x ≠ f y
  blocked : ∀ x, p ≤ P.date x →
    u.B (P.scale x) ≤ s (P.key x (f x)) + (P.date x-p)
  ready : ∀ x, p ≤ P.date x+A.M → P.date x < p → P.enough p s f x

variable {P}

theorem History.safe (r : P.History (p+1) s f) (e : G.Adj x y)
    (a : P.date x = p) (d : p < P.date y) (m : c ∈ P.available p s f z x) : c ≠ f y := by
  intro used
  subst c
  obtain ⟨v,w⟩ := mem_filter.mp m
  by_cases b : P.date x+2 ≤ P.level y
  · have l : y ∈ P.high x := mem_filter.mpr ⟨mem_upper.mpr b,e⟩
    exact (Finset.mem_sdiff.mp v).2 (mem_image_of_mem f (mem_filter.mpr ⟨l,d⟩))
  have l := (P.interval y).2
  have h := u.B_max (P.scale y)
  have := A.long
  have eq := P.common e (by omega) (by omega) (r.padded y d)
  have no := w.2.1
  rw [eq] at no
  have q := r.blocked y d
  omega

theorem History.before (r : P.History (p+1) s f) (x : V)
    (lo : P.date x ≤ p) (hi : p ≤ P.date x+A.M) : P.enough (p+1) s f x := by
  rcases hi.eq_or_lt with e|e
  · exact P.initial r.bound f x (by omega)
  exact r.ready x (by omega) (by omega)

theorem History.extend (r : P.History (p+1) s f) (good : P.stable p s f z)
    (old : ∀ y, p < P.date y → g y = f y)
    (use : ∀ x, P.date x = p → g x ∈ P.available p s f z x)
    (diff : ∀ x y, P.date x = p → P.date y = p → P.scale x = P.scale y →
      G.Adj x y → g x ≠ g y) :
    P.History p (fun k => u.advance (s k) (z k)) g := by
  have lit (x : V) (d : P.date x = p) : P.lit s z x (g x) := (mem_filter.mp (use x d)).2
  refine ⟨fun k => u.advance_bound (r.bound k) _,?_,?_,?_,?_,?_⟩
  · intro x m
    rcases m.eq_or_lt with a|a
    · exact P.available_sub _ _ _ _ _ (use x a.symm)
    rw [old x a]
    exact r.member x a
  · intro x m
    rcases m.eq_or_lt with a|a
    · exact (lit x a.symm).1
    rw [old x a]
    exact r.padded x a
  · intro x y m n e
    rcases m.eq_or_lt with a|a <;> rcases n.eq_or_lt with b|b
    · intro h
      have k := lit x a.symm
      rw [h] at k
      exact diff x y a.symm b.symm (P.same_scale e (by omega) k (lit y b.symm)) e h
    · rw [old y b]
      exact r.safe e a.symm b (use x a.symm)
    · rw [old x a]
      exact (r.safe e.symm b.symm a (use y b.symm)).symm
    rw [old x a,old y b]
    exact r.different x y a b e
  · intro x m
    rcases m.eq_or_lt with a|a
    · rw [P.reset (lit x a.symm)]
      omega
    rw [old x a]
    have b := r.blocked x a
    have one : ∀ j m, j ≤ u.advance j m + 1 := by
      intro j m
      cases j with
      | zero => exact Nat.zero_le _
      | succ j => rw [advance]
    have := one (s (P.key x (f x))) (z (P.key x (f x)))
    omega
  intro x h d
  exact P.step d h (r.before x d.le h) good old lit

end
end AHC.Schedule.Timing.Input
