import AsymptoticHadwiger.TwinConflicts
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

variable (c' : ReturnCopy p d z δ L C J G cost)

theorem omit_bound (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z) (thin : ((d.O \ C).card:ℝ) ≤ z^995)
    (a : c.candidate v) (b : c'.candidate v) :
    ((c.omitFor c' v).card:ℝ) ≤ (profile d L v).card + ((incident d v).card:ℝ) + z^996 := by
  have h := c.few_excluded few a.1.1.sample
  have k := c'.few_excluded few b.1.1.sample
  have m : (conflicts d v (profile d L v)).card ≤
      (profile d L v).card + (incident d v).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)) 1)
  have s : ((c.omitFor c' v).card:ℝ) ≤
      (profile d L v).card + ((incident d v).card:ℝ) + 1 + (d.O \ C).card +
        (c.excluded v).card + (c'.excluded v).card := by
    unfold omitFor
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right m _)) _)) _)
  obtain ⟨F,U,space,_⟩ := c.space.space
  have le : 1 ≤ z := by linarith only [space.large]
  linarith only [s,thin,h,k,one_le_pow₀ le (n:=995),
    pow_le_pow_right₀ le (by decide : 401 ≤ 995),
    power_gap space.large (by decide : 995 < 996) (by norm_num : (4:ℝ) ≤ 3000)]

def price (v : ℕ) := ((profile d L v).card:ℝ) + ((c.family ∪ c'.family).card:ℝ)/p.L

theorem within (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z) (thin : ((d.O \ C).card:ℝ) ≤ z^995)
    (a : c.candidate v) (b : c'.candidate v)
    (h : c.price c' v + (incident d v).card + z^997 < value p d) : c.Affordable c' v := by
  refine ⟨_,c.avoid c',fun _ m => c.eligible_both c' m,?_⟩
  obtain ⟨F,U,space,_⟩ := c.space.space
  have le : 1 ≤ z := by linarith only [space.large]
  unfold price at h
  linarith only [h,c.charge (v:=v) c',c.omit_bound c' few thin a b,
    pow_le_pow_right₀ le (by decide : 183 ≤ 996),pow_le_pow_right₀ le (by decide : 990 ≤ 996),
    power_gap space.large (by decide : 996 < 997) (by norm_num : (3:ℝ) ≤ 3000)]

end ReturnCopy
end
end AHC.State.Sample
