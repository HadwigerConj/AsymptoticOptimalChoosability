import AsymptoticHadwiger.PairConfiguration
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ContactData
variable (a : ContactData p d z δ L C P W J k f n x i h q u l)
  (r : ReturnLine p d L J W T (f n) u i g m)
include a r

theorem designations (s : EndSpace p d z δ L C P J k f n) (hs : δ ≤ 1/100)
    (size : k = ⌈6/δ⌉₊) (supply : MateSupply p d L C z) (few : (2:ℝ)^(k+k) ≤ z) :
    ∃ j, PathPair.Configuration p d (z^120) δ L C P (T.erase (f n))
      (insert x P ∪ T.erase (f n)) J f g n m x j ∧ L j x := by
  have p := a.pair r s hs size supply few
  have sz := a.capacity r hs
  have sub := a.smaller r
  have c := a.comp
  have b : (insert x P ∪ T.erase (f n)).card + 1 ≤ ⌈6/δ⌉₊ :=
    (Nat.add_le_add_left (by decide : 1 ≤ 4) _).trans ((Nat.le_add_right _ _).trans sz)
  have le : (insert x P ∪ T.erase (f n)).card ≤ k := by rw [size]; exact (Nat.le_add_right _ _).trans b
  exact p.configuration (size ▸ s) b (sub.trans c.sub) (c.sample.mono sub) c.attach c.inc c.priv
    c.sees (fun v m h => a.miss ⟨v,r.beyond m,h⟩) (a.clean r) supply
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le.trans (Nat.le_add_right _ _))).trans few)

end ContactData
end
end AHC.State.Sample
