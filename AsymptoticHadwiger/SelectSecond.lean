import AsymptoticHadwiger.SecondPartition
import AsymptoticHadwiger.InsertionMargin
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)
variable {loss : Names} {pieces : Finset Names} {ε : ℝ}

set_option maxRecDepth 4096 in
theorem select {t : ℕ} {α : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (ht : 1 < (t:ℝ))
    (many : (3:ℝ)^⌈19/δ^2⌉₊ * 2 ≤ scale t) :
    let p := paperParams δ hd t ht
    ∀ (c : ReturnCopy p d (scale t) δ L C J G cost),
    c.Ready → c.Partition w loss pieces → c.movable B w α →
    ∃ v ∈ B, SelectedAt d L (remainingLabels L c.P c.W (c.f 0)) pieces ⌈19/δ^2⌉₊ v := by
  intro p c r part mov
  obtain ⟨F,U,space,ext⟩ := c.space.space
  have prof := c.config.setup.rules
  have inside : B ⊆ C := fun _ m => (mov.2 _ m).1.1.1.inside
  have active : remainingLabels L c.P c.W (c.f 0) ⊆ ↑d.A := fun i l =>
    prof.active _ (c.config.setup.sub c.pair.ap) i l.1.1
  have inv : 1/p.β = (t:ℝ)^(δ^2/25) := by
    change 1/((t:ℝ)^(-(δ^2/25))) = _
    rw [Real.rpow_neg (zero_lt_one.trans ht).le,one_div,inv_inv]
  have count := part.count
  rw [inv] at count
  apply select_candidate space hd hs ht ext prof inside mov.1 active _ (Nat.cast_le.mpr count) many
  intro v m l h
  have b := mov.2 v m
  exact ((r v b.1).1 w b.2.1).cover l h.1

theorem capacity (c : ReturnCopy p d z δ L C J G cost) (v w : ℕ) :
    (insert v (insert w c.S)).card ≤ c.S.card + 2 ∧
    (insert v (insert w c.S)).card + 2 ≤ ⌈6/δ⌉₊ := by
  have a := (card_insert_le v (insert w c.S)).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
  exact ⟨a,(Nat.add_le_add_right a 2).trans ((Nat.le_add_right _ _).trans c.size)⟩

end ReturnCopy
end
end AHC.State.Sample
