import AsymptoticHadwiger.CopyLabels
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

def excluded (v : ℕ) :=
  (c.S ∪ exceptions d p.q (z^120) c.S) ∪ failed d p.q (z^120) (insert v c.S)

def family := substitutes p d (z^120) L C c.S (c.f 0)

theorem family_sub : c.family ⊆ d.O := (filter_subset _ _).trans c.config.setup.rules.sub

theorem outside (wc : w ∈ C) (good : w ∉ c.excluded v) :
    Additional p d (z^120) C c.S w ∧ Sampled d p.q (z^120) (insert v (insert w c.S)) := by
  obtain ⟨l,r⟩ := notMem_union.mp good
  obtain ⟨o,e⟩ := notMem_union.mp l
  have h : Sampled d p.q (z^120) (insert w (insert v c.S)) := by_contra fun m =>
    r (mem_filter.mpr ⟨c.config.setup.rules.sub wc,m⟩)
  exact ⟨⟨wc,o,h.mono (insert_subset_insert _ (subset_insert _ _)),e⟩,by rw [insert_comm]; exact h⟩

theorem allowed (wc : w ∈ C) (good : w ∉ c.excluded v) (non : w ∉ c.family) :
    c.eligible v w :=
  ⟨(c.outside wc good).1,fun h => non (mem_filter.mpr ⟨wc,h⟩),(c.outside wc good).2⟩

theorem few_excluded (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z)
    (h : Sampled d p.q (z^120) (insert v c.S)) : ((c.excluded v).card:ℝ) ≤ z^401 := by
  obtain ⟨F,U,space,ext⟩ := c.space.space
  have one : 1 ≤ z := by linarith only [space.large]
  have ss : c.S.card ≤ ⌈6/δ⌉₊ := (Nat.le_add_right _ _).trans c.width
  have sz : (c.S.card:ℝ) ≤ z :=
    (show (c.S.card:ℝ) ≤ 2^c.S.card by exact_mod_cast (Nat.lt_two_pow_self (n:=c.S.card)).le).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ss).trans few)
  have fail := space.failed_le ext h ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    ((Nat.add_le_add_right (card_insert_le _ _) 2).trans c.width)).trans few)
  have e := exceptions_size ext (by positivity : 0 ≤ z^120) c.config.sampled.sub
  have b := (e.trans (mul_le_mul sz (pow_le_pow_left₀
    (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) space.nonneg))
    space.exception_bound 2) (sq_nonneg _) (by linarith : 0 ≤ z)))
  rw [← pow_mul,← pow_succ'] at b
  have bound : ((c.excluded v).card:ℝ) ≤ c.S.card + (exceptions d p.q (z^120) c.S).card +
      ((failed d p.q (z^120) (insert v c.S)).card:ℝ) := by
    unfold excluded
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  linarith only [bound,sz,fail,b,le_self_pow₀ one (by decide : 400 ≠ 0),
    pow_le_pow_right₀ one (by decide : 122*2+1 ≤ 400),
    power_gap space.large (by decide : 400 < 401) (by norm_num : (3:ℝ) ≤ 3000)]

end ReturnCopy
end
end AHC.State.Sample
