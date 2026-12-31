import AsymptoticHadwiger.InsertionMargin
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}


set_option maxRecDepth 4096 in
theorem EndSelection.covers (s : EndSpace p d z δ L C P J k f n)
    (e : EndSelection p d z δ L C P B A W J k f n x i h u b)
    (part : OutsidePieces d C (parity f n 1) M pieces)
    (keep : ∀ x ∈ C, x ∉ M → EndCandidate d p.q (z^120) L P (f n) (f (n-1)) x →
      x ∈ Y ∨ x ∈ W)
    (supply : InsertionSupply d (f n) Y a)
    (small : (M.card:ℝ) ≤ z^994) (number : (pieces.card:ℝ) ≤ z^2)
    (margin : z^996 ≤ a)
    (labels : K = chosenLabels L P A J (f n) u) :
    ∀ j ∈ K, ∃ R ∈ usablePieces p d z L P (f n) x i K pieces, AHC.Path.contact L R j := by
  obtain ⟨F,U,space,ext⟩ := s.space
  have one : 1 ≤ z := by linarith only [space.large]
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show (insert x P).card+2 ≤ P.card+3 by have := card_insert_le x P; omega)).trans s.few
  have cost := s.blocked e.comp.priv
  have loss : ((M ∪ blockedAt d p.q (z^120) P i).card:ℝ) ≤ z^995 := by
    have add := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le M (blockedAt d p.q (z^120) P i))
    rw [Nat.cast_add] at add
    linarith only [add,cost,small,pow_le_pow_right₀ one (by decide : 800 ≤ 994),
      power_gap space.large (by decide : 994 < 995) (by norm_num : (2:ℝ) ≤ 3000)]
  have ok := supply.available space ext (e.comp.sample.mono e.comp.fixed) few loss number margin
  subst K
  intro j m
  obtain ⟨R,w,v,t⟩ := e.entry s part keep ok m
  exact ⟨R,mem_filter.mpr ⟨w,j,m,v,t⟩,v,t.mem,t.hit⟩

end
end AHC.State.Sample
