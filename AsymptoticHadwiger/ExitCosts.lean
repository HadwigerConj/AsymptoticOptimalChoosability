import AsymptoticHadwiger.ExteriorOdd
import AsymptoticHadwiger.ReachedCount

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

theorem CutCosts.shrink (c : CutCosts p y a cost M D) (sub : N ⊆ M) :
    CutCosts p y a cost N D := by
  refine ⟨c.nb,c.price,c.maxCost,?_⟩
  have l : (N.card:ℝ) ≤ M.card := Nat.cast_le.mpr (card_le_card sub)
  linarith only [l,c.budget]

theorem SamplingSpace.cut_inside (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (sample : Sampled d p.q (z^120) B) (few : (2:ℝ)^(B.card+2) ≤ z)
    (reg : Region d W (z^945)) (loss : z^940 + (Z.card:ℝ) ≤ z^945) :
    (W \ (Z ∪ failed d p.q (z^120) B)).Nonempty := by
  obtain ⟨x,m⟩ := reg.ne
  have deg := (reg.deg _ m).trans
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  have bd : ((Z ∪ failed d p.q (z^120) B).card:ℝ) ≤ Z.card +
      ((failed d p.q (z^120) B).card:ℝ) := by exact_mod_cast card_union_le _ _
  have one : 1 < z := by linarith only [space.large]
  have lt : ((Z ∪ failed d p.q (z^120) B).card:ℝ) < W.card := by
    linarith only [deg,loss,bd,space.failed_le vld sample few,
      pow_lt_pow_right₀ one (by decide : 400 < 940)]
  obtain ⟨u,w,n⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp lt)
  exact ⟨u,mem_sdiff.mpr ⟨w,n⟩⟩

theorem exit_costs {t : ℕ} (hd : 0 < δ) (ht : 1 < (t:ℝ))
    (space : SamplingSpace (paperParams δ hd t ht) U (scale t))
    (vld : Extremal (paperParams δ hd t ht) F U d)
    (sample : Sampled d (paperParams δ hd t ht).q (scale t^120) B)
    (few : (2:ℝ)^(B.card+2) ≤ scale t)
    (total : (M.card:ℝ) ≤ scale t^994)
    (loss : scale t^940 + (Z.card:ℝ) ≤ scale t^945)
    (count : D.card ≤ 2) (small : ∀ S ∈ D, S.card ≤ B.card+1) (O : Names) :
    let p := paperParams δ hd t ht
    CutCosts p (scale t^120) (scale t^300+1) (scale t^50)
      (omitAt O M Z B (failed d p.q (scale t^120) B)) D := by
  intro p
  have one : 1 ≤ scale t := by linarith only [space.large]
  have f : (B.card:ℝ) < 2^B.card := by exact_mod_cast Nat.lt_two_pow_self (n:=B.card)
  have b := f.trans_le ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_add_right _ _)).trans few)
  have a : ((M ∪ Z ∪ B).card:ℝ) ≤ M.card + (Z.card:ℝ) + B.card := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have bound : ((M ∪ Z ∪ B).card:ℝ) ≤ scale t^995 := by
    linarith only [a,total,loss,b,one_le_pow₀ one (n:=940),
      pow_le_pow_right₀ one (by decide : 945 ≤ 994),
      power_gap space.large (by decide : 1 < 994) (by norm_num : (2:ℝ) ≤ 3000),
      power_gap space.large (by decide : 994 < 995) (by norm_num : (3:ℝ) ≤ 3000)]
  exact (piece_costs hd ht space vld sample few bound count small 0).shrink
    (sdiff_subset.trans (subset_insert _ _))

end
end AHC.State.Sample
