import AsymptoticHadwiger.FrequentPieces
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

def material (w : ℕ) :=
  C.filter fun u => c.eligible w u ∧ ∀ b ∈ c.S.erase (c.f 0), ¬d.G.Adj b u

def losses (w : ℕ) (R : Names) := (((d.O \ C) ∪ c.excluded w) ∪ R).erase (c.f 1)

theorem second_pieces {R : Names} (a : Classes.Pieces p d z L (c.material w) R pieces)
    (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z) (thin : ((d.O \ C).card:ℝ) ≤ z^994)
    (samp : Sampled d p.q (z^120) (insert w c.S)) :
    c.Partition w (c.losses w R) pieces := by
  obtain ⟨F,U,space,_⟩ := c.space.space
  have m := c.pair.path
  have tip := c.pair.ps (m.line.inside 1 m.len)
  refine ⟨⟨a.apart,?_,?_⟩,notMem_erase _ _,?_,a.count,a.regions,a.freq,a.thick⟩
  · intro B h t k
    obtain ⟨_,e,l⟩ := mem_filter.mp (a.sub B h k)
    exact ⟨e.1,e.2.1,l⟩
  · intro t o out l _
    have ne : t ≠ c.f 1 := fun eq => out (eq.symm ▸ tip)
    have skip := notMem_union.mp (show t ∉ (d.O \ C ∪ c.excluded w) ∪ R from
      fun k => l (mem_erase.mpr ⟨ne,k⟩))
    obtain ⟨tC,b⟩ := notMem_union.mp skip.1
    have h : t ∈ C := by_contra fun e => tC (mem_sdiff.mpr ⟨o,e⟩)
    obtain ⟨ad,pair⟩ := c.outside h b
    refine ⟨ad,?_⟩
    by_cases yes : Substitute p d (z^120) L C c.S (c.f 0) t
    · exact .inl yes
    by_cases seen : ∃ b ∈ c.S.erase (c.f 0), d.G.Adj b t
    · exact .inr (.inl seen)
    exact .inr (.inr (a.cover _ (mem_filter.mpr ⟨h,⟨ad,yes,pair⟩,
      fun _ m e => seen ⟨_,m,e⟩⟩) skip.2))
  have one : 1 ≤ z := by linarith only [space.large]
  have sz : ((c.losses w R).card:ℝ) ≤ ((d.O \ C).card:ℝ) + (c.excluded w).card + R.card := by
    unfold losses
    exact_mod_cast (card_le_card (erase_subset _ _)).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  linarith only [sz,thin,c.few_excluded few samp,a.small,
    pow_le_pow_right₀ one (by decide : 401 ≤ 994),pow_le_pow_right₀ one (by decide : 991 ≤ 994),
    power_gap space.large (by decide : 994 < 995) (by norm_num : (3:ℝ) ≤ 3000)]

end ReturnCopy
end
end AHC.State.Sample
