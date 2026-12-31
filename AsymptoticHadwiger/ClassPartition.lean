import AsymptoticHadwiger.FrequentClasses
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {B' A R : Names} {D E : Finset Names} {K : ℕ → Names}

namespace Classes

structure Index (p : Params) (d : Data) (z : ℝ) (L : ℕ → ℕ → Prop)
    (C : Names) (K : ℕ → Names) : Prop where
  inside : C ⊆ d.O
  count : ((C.image K).card:ℝ) ≤ z
  same : ∀ x ∈ C, ∀ v ∈ C, K x = K v → rounded p d x = rounded p d v ∧ (∀ i, L i x ↔ L i v)

structure Pieces (p : Params) (d : Data) (z : ℝ) (L : ℕ → ℕ → Prop)
    (W loss : Names) (D : Finset Names) : Prop where
  small : (loss.card:ℝ) ≤ z^991
  count : D.card ≤ ⌈1/p.β⌉₊
  sub : ∀ R ∈ D, R ⊆ W
  cover : ∀ x ∈ W, x ∉ loss → ∃ R ∈ D, x ∈ R
  apart : Separated d.G D
  regions : ∀ R ∈ D, Region d R (z^945)
  freq : ∀ R ∈ D, ∀ i ∈ d.A, (contact L R i).Nonempty → z^945 ≤ (contact L R i).card
  thick : ∀ R ∈ D, ∀ x ∈ R, z^945 ≤ ((R.filter fun u => rounded p d u = rounded p d x).card:ℝ)

theorem region (big : 3000 ≤ z) (c : W ⊆ C) (ix : Index p d z L C K)
    (a : Region d W (z^960)) : Region d (frequent K W (z^948)) (z^945) := by
  have one : 1 ≤ z := by linarith only [big]
  have pos := zero_lt_one.trans_le one
  have b := cost (by positivity : 0 ≤ z^948) c ix.count
  rw [← pow_succ',show 948+1 = 949 by decide] at b
  have loss : z^945 + ((W \ frequent K W (z^948)).card:ℝ) ≤ z^960 := by
    linarith only [b,pow_le_pow_right₀ one (by decide : 945 ≤ 949),
      power_gap big (by decide : 949 < 960) (by norm_num : (2:ℝ) ≤ 3000)]
  have m := a.delete (by positivity) loss
  have eq : W \ (W \ frequent K W (z^948)) = frequent K W (z^948) := by
    ext x
    simp only [mem_sdiff]
    have u : x ∈ frequent K W (z^948) → x ∈ W := fun k => sub k
    tauto
  rwa [eq] at m

theorem frequencies (big : 3000 ≤ z) (c : R ⊆ C) (ix : Index p d z L C K)
    (m : x ∈ frequent K R (z^948)) :
    z^945 ≤ (((frequent K R (z^948)).filter fun u => rounded p d u = rounded p d x).card:ℝ) ∧
    ∀ i, L i x → z^945 ≤ (contact L (frequent K R (z^948)) i).card := by
  have h := (pow_le_pow_right₀ (by linarith only [big] : 1 ≤ z)
    (by decide : 945 ≤ 948)).trans (many m)
  constructor
  · apply h.trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro t b
    obtain ⟨k,e⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨k,(ix.same _ (c (sub k)) _ (c (sub m)) e).1⟩
  intro i l
  apply h.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t b
  obtain ⟨k,e⟩ := mem_filter.mp b
  exact mem_filter.mpr ⟨k,((ix.same _ (c (sub k)) _ (c (sub m)) e).2 i).mpr l⟩

end Classes
end
end AHC.State.Sample
