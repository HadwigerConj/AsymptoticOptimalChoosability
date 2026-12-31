import AsymptoticHadwiger.TileOffer
import AsymptoticHadwiger.CoinRest

namespace AHC.Cells.Prepared
open Finset Real Coin Tiling
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 512
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  {S U W : Finset V} {d m t : ℕ} {a b c θ ξ N ε : ℝ} {r : V → ℝ}
  (P : Prepared F d a b ε t) {v : V}

variable {P} {β : Type} [Fintype β] [DecidableEq β]
  {B : β → Finset V} (Q : ∀ k, P.Offer G (B k) m r)

abbrev Lottery (ξ : ℝ) := Tickets ξ (fun k => laws (Q k))

theorem lottery (ht : 0 < t) (x : 0 ≤ ξ) (hi : ξ ≤ 1) : Nonempty (Lottery Q ξ) :=
  tickets ht x hi (fun k j => (Q k j).draw.valid)

abbrev Coins (V β : Type) (t : ℕ) := Finset (β × Ticket (Bits V) t)

def winners (k : β) (x : Ticket (Bits V) t) := selected (samples (Q k)) x

def choices (D : Lottery Q ξ) (k : β) (A : Coins V β t) := winners Q k (D.pick k A)

theorem saved (D : Lottery Q ξ) (ht : 0 < t)
    (pos : 0 ≤ ξ) (tiny : 2*ξ ≤ 1) (z : 0 ≤ θ)
    (nz : 0 ≤ b) (nn : 0 ≤ c) (erase : b*c ≤ ξ)
    (size : (U.card:ℝ) ≤ N) (small : θ*(2*m+2*N*c) ≤ ξ)
    (k : β) (cap : ∀ v ∈ B k, 0 ≤ r v ∧ r v ≤ c) :
    Saving univ D.law (choices Q D k) U θ (gain ε ξ r (B k)) := by
  exact D.saving k ht pos z
    (fun j => ((Q k j).trial nz nn (fun v a => (cap v a).2)).saving z nn erase size small)
    (fun v _ => gain_bound (Q k) pos tiny (fun v a => (cap v a).1) ht v)

theorem missed (D : Lottery Q ξ) (ht : 0 < t)
    (pos : 0 ≤ ξ) (tiny : 2*ξ ≤ 1) (e : ε ≤ 1) (z : 0 ≤ θ)
    (nz : 0 ≤ b) (nn : 0 ≤ c) (erase : b*c ≤ ξ)
    (size : (U.card:ℝ) ≤ N) (small : θ*(2*m+2*N*c) ≤ ξ)
    (cap : ∀ k, ∀ v ∈ B k, 0 ≤ r v ∧ r v ≤ c)
    {w : V → ℝ} (box : ∀ v ∈ U, 0 ≤ w v ∧ w v ≤ 2) {y : ℝ}
    (ok : ∀ v ∈ U, exp (-(∑ k, gain ε ξ r (B k) v)) ≤ y) (δ : ℝ) :
    prob univ D.law (fun A => y*(∑ v ∈ U, w v) + δ <
      ∑ v ∈ Coin.missed U (choices Q D) univ A, w v) ≤ exp (-(θ*δ)) := by
  apply missed_tail D.valid z (scope := Coin.group (Ticket (Bits V) t))
    (fun _ _ => subset_univ _) (fun k _ => (D.reads k).comp (winners Q k))
    (fun _ _ _ _ n => Copies.apart n univ) _
    (fun k _ => saved Q D ht pos tiny z nz nn erase size small k (cap k)) box ok
  intro k _ v _
  unfold gain
  split
  · rename_i h
    exact mul_nonneg (mul_nonneg (mul_nonneg pos (sub_nonneg.mpr tiny))
      (sub_nonneg.mpr e)) (cap k v h).1
  exact le_rfl

end
end AHC.Cells.Prepared
