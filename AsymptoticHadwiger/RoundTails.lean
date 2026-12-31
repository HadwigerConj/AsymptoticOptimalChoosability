import AsymptoticHadwiger.RoundLocal
import AsymptoticHadwiger.RoundAvoid

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local Cells
open Cells.Prepared
set_option synthInstance.maxSize 512
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

variable [DecidableEq C] {R : V → Finset C} {U W : Finset V} {i : Fin u.L}
variable {j : Fin t} {ψ : ℝ} {k : C × Finset V}

variable [Fintype C] {P} (h : P.Ready i q U R ψ) (Q : P.Offers i q U R)

namespace Ready
include h

theorem detects (O : P.Order i q) : P.Detects (P.fails Q O) := by
  intro x z z' e
  by_cases a : x ∈ P.groupAt i q
  · have tests (j : Fin t) : P.cellFails Q x j z = P.cellFails Q x j z' := by
      by_cases n : x ∈ (P.tiles i q).vertices j
      · unfold cellFails exceeds
        rw [h.same_live Q (P.block_near n) e]
      simp [cellFails,n]
    unfold fails shortList exceeds
    simp only [h.same_left a e,h.same_live Q (P.later_near O a) e,tests]
  simp [fails,a]

variable (bd : u.Bounds i t B) (D : Lottery Q u.ξ)

include bd

theorem list_tail (lo : 1 ≤ L) (hi : L ≤ 11/5) (a : x ∈ P.groupAt i q) :
    prob univ D.law (fun S => P.shortList i R x (fun k => D.pick k S)) ≤
      exp (-(4*u.rate i t)) := by
  have b := bd.big
  have pos : 0 < u.roundSlack i t := by unfold roundSlack; positivity
  have low : 1 ≤ (t:ℝ) := by exact_mod_cast b
  have le : u.roundSlack i t ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos low (by linarith only [u.r_pos i])
  apply (D.lower u.pos.le (P.injective x)
    ((card_le_card (h.sub x a)).trans (P.length lo hi x)) pos le).trans
  rw [exp_le_exp]
  linarith only [bd.lower]

theorem weight_tail (size : (W.card:ℝ) ≤ u.capacity i t)
    (w : V → ℝ) (box : ∀ x ∈ W, 0 ≤ w x ∧ w x ≤ 2) :
    prob univ D.law (fun S => P.exceeds Q W w (fun k => D.pick k S)) ≤
      exp (-(4*u.rate i t)) := by
  have small : 2*u.ξ ≤ 1 := by linarith only [u.small]
  have eps : u.ε ≤ 1 := by unfold ε; linarith only [u.small]
  have pos : 0 ≤ u.tilt i t := by unfold tilt; positivity
  have b : 0 ≤ u.outLimit i t := by unfold outLimit; positivity
  have z : 0 ≤ u.cap i t := by unfold Schedule.cap; positivity
  have sub : U ∩ W ⊆ W := inter_subset_right
  have a := Prepared.missed Q D P.big u.pos.le small eps pos b z bd.erase
    ((Nat.cast_le.mpr (card_le_card sub)).trans size) bd.second h.cap
    (fun v m => box v (sub m))
    (fun v m => P.miss_rate (mem_inter.mp m).1 (h.positive v (mem_inter.mp m).1))
    (u.tolerance i t)
  have e (S : Coins V (C × Finset V) t) :
      Coin.missed (U ∩ W) (Prepared.choices Q D) univ S =
        P.live Q (fun k => D.pick k S) ∩ W := by
    unfold Coin.missed Input.live Prepared.choices chosen
    ext
    simp only [mem_inter,Finset.mem_sdiff]
    tauto
  simp only [e] at a
  exact a.trans (exp_monotone (neg_le_neg bd.upper))

end Ready
end
end AHC.Schedule.Timing.Input
