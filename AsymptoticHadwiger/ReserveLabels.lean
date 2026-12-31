import AsymptoticHadwiger.SelectEnds

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}


def blockedAt (d : Data) (q y : ℝ) (P : Names) (i : ℕ) :=
  exceptional d q y i ∪ exceptions d q y P

set_option maxRecDepth 4096 in
theorem EndSpace.blocked (s : EndSpace p d z δ L C P J k f n)
    (pr : PrivateAt L P (f n) i) :
    ((blockedAt d p.q (z^120) P i).card:ℝ) ≤ z^800 := by
  obtain ⟨F,U,space,vld⟩ := s.space
  have one : 1 ≤ z := by linarith only [space.large]
  have zp := zero_lt_one.trans_le one
  have few : (P.card:ℝ) ≤ z := by
    have b : (P.card:ℝ) < 2^P.card := by exact_mod_cast Nat.lt_two_pow_self (n:=P.card)
    exact b.le.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.le_add_right P.card 3)).trans s.few)
  have pc := s.setup.sub
  have lab := s.setup.rules.active _ (pc (s.setup.first.line.inside n le_rfl)) _ pr.1
  have a := exceptional_card vld (by positivity : 0 ≤ z^120) lab
  have b := exceptions_size vld (by positivity : 0 ≤ z^120) s.setup.first.sample.sub
  have bound : z^120 * (p.R * p.ρ) ≤ z^122 := by
    have c := mul_le_mul space.rank space.rho space.nonneg zp.le
    exact (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ z^120)).trans_eq (by ring)
  have cost : P.card * (z^120 * (p.R * p.ρ))^2 ≤ z^245 := by
    have := space.nonneg
    exact (mul_le_mul few (pow_le_pow_left₀ (by positivity) bound 2)
      (by positivity) zp.le).trans_eq (by ring)
  have add : ((blockedAt d p.q (z^120) P i).card:ℝ) ≤
      (exceptional d p.q (z^120) i).card + ((exceptions d p.q (z^120) P).card:ℝ) := by
    unfold blockedAt
    exact_mod_cast card_union_le _ _
  linarith only [add,b.trans cost,a.trans bound,
    pow_le_pow_right₀ one (by decide : 122 ≤ 245),
    power_gap space.large (by decide : 245 < 800) (by norm_num : (2:ℝ) ≤ 3000)]

set_option maxRecDepth 4096 in
theorem EndSpace.reserve (s : EndSpace p d z δ L C P J k f n)
    (pr : PrivateAt L P (f n) i) (x : ℕ) :
    ∃ Z, Reserved p d (z^120) P Z i x ∧ z^940 + (Z.card:ℝ) ≤ z^945 := by
  obtain ⟨F,U,space,_⟩ := s.space
  have one : 1 ≤ z := by linarith only [space.large]
  let W := blockedAt d p.q (z^120) P i
  refine ⟨insert x P ∪ W,⟨subset_union_left,subset_union_left.trans subset_union_right,
    subset_union_right.trans subset_union_right⟩,?_⟩
  have a : (↑(P.card+3):ℝ) < 2^(P.card+3) :=
    by exact_mod_cast Nat.lt_two_pow_self (n:=P.card+3)
  have c : ((insert x P ∪ W).card:ℝ) ≤ (P.card:ℝ)+1 + (W.card:ℝ) :=
    by exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)
  have b : (W.card:ℝ) ≤ z^800 := s.blocked pr
  have u := a.trans_le s.few
  push_cast at u
  linarith only [c,b,u,pow_le_pow_right₀ one (by decide : 800 ≤ 940),
    power_gap space.large (by decide : 1 < 940) (by norm_num : (2:ℝ) ≤ 3000),
    power_gap space.large (by decide : 940 < 945) (by norm_num : (3:ℝ) ≤ 3000)]

end
end AHC.State.Sample
