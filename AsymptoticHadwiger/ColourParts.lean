import AsymptoticHadwiger.LocalEnlarge
import AsymptoticHadwiger.LocalBudget

namespace AHC.Local
open Finset Coin Cells
noncomputable section
open scoped Classical
variable {V ι β : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {r d l n t : ℕ} {D ζ : ℝ} {f : V → Finset V} {x y z : V} {H : Finset V}
  {L : V → Finset β} {A : Finset β}

theorem Parts.size (P : Parts G d) (h : Bounded G univ D) (nn : 0 ≤ D) (x : V) :
    ((P.part x).card:ℝ) ≤ (1+D)^d := by
  apply le_trans _ (ball_size h nn d x)
  exact Nat.cast_le.mpr (card_le_card (fun y m => mem_ball.mpr (P.short x x (P.mem x) y m)))

omit [DecidableEq V] in
theorem Parts.inside (P : Parts G d) (m : P.Padded r x) (s : Short G r H) (a : x ∈ H) :
    H ⊆ P.part x := fun y b => m (mem_ball.mpr (s x a y b))

/-- For a vertex with a list of n colours, the number of colours
whose part misses some vertex of its ball is at most ωt. -/
def GoodParts (G : SimpleGraph V) (L : V → Finset β) (r d t : ℕ) (ω : ℝ)
    (P : β → Parts G d) :=
  ∀ x, (Records.count (L x) (fun j => ¬(P j).Padded r x):ℝ) ≤ ω*t

theorem colour_parts {ω : ℝ} (o : 0 < ω)
    (T : Partition G (2*r) d l (ω/10)) (deg : Bounded G univ D) (nn : 0 ≤ D)
    (lists : ∀ x, L x ⊆ A) (size : ∀ x, (L x).card = n) (upper : n ≤ 5*t)
    (large : Real.log 4 + ((l+l:ℕ):ℝ)*Real.log (1+D) ≤ (ω/5)*n/8) :
    ∃ P, GoodParts G L r (r+d+r) t ω P := by
  letI := T.dec
  have det : Determined G l T.coins T.support (fun S x => (T.outcome S x).Nonempty) :=
    fun x S U a b e => congrArg Finset.Nonempty (T.determined x S U a b e)
  have keep (x : V) : 1-ω/5/2 ≤ prob T.coins T.p (fun S => (T.outcome S x).Nonempty) :=
    (show 1-ω/5/2 ≤ 1-ω/10 by linarith).trans (T.survival x)
  obtain ⟨S,s,h⟩ := concentrate deg nn T.valid T.nonempty det keep lists size large
  choose P k using fun j => (T.parts _ (s j)).enlarge
  refine ⟨P,fun x => ?_⟩
  have b : (n:ℝ) ≤ 5*t := by exact_mod_cast upper
  apply le_trans _ ((h x).trans (show ω/5*n ≤ ω*t by
    linarith only [mul_le_mul_of_nonneg_left b o.le]))
  apply Nat.cast_le.mpr
  rw [Levels.count_eq (fun j => ¬(P j).Padded r x),
    Levels.count_eq (fun j => ¬(T.outcome (S j) x).Nonempty)]
  apply card_le_card
  intro j m
  obtain ⟨a,b⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨a,mt (k j x) b⟩

end
end AHC.Local
