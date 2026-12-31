import AsymptoticHadwiger.LocalCoins

namespace AHC.Local
open Finset Coin
noncomputable section

variable {ι : Type} [DecidableEq ι] {A B C : Finset ι} {p : ι → ℝ}
  {S : Finset (ℕ × ι)} {x y : ℕ × ι} {n : ℕ} {δ : ℝ}

def slots (n : ℕ) (A : Finset ι) := range n ×ˢ A

omit [DecidableEq ι] in
@[simp] theorem mem_slots : x ∈ slots n A ↔ x.1 < n ∧ x.2 ∈ A := by
  simp [slots]

omit [DecidableEq ι] in
theorem slots_mono {m : ℕ} (h : m ≤ n) (s : B ⊆ A) : slots m B ⊆ slots n A := by
  intro i hi
  obtain ⟨a,b⟩ := mem_slots.mp hi
  exact mem_slots.mpr ⟨a.trans_le h,s b⟩

def rate (p : ι → ℝ) (x : ℕ × ι) := p x.2

omit [DecidableEq ι] in
theorem valid_slots (v : Valid A p) : Valid (slots n A) (rate p) :=
  fun _ m => v _ (mem_slots.mp m).2

/-- The first occupied slot has a unique head, namely x. -/
def Wins (S : Finset (ℕ × ι)) (B : Finset ι) (x : ℕ × ι) : Prop :=
  S ∩ slots (x.1+1) B = {x}

theorem Wins.mem (h : Wins S B x) : x ∈ S ∧ x.2 ∈ B := by
  have e : x ∈ S ∩ slots (x.1+1) B := h.symm ▸ mem_singleton_self _
  exact ⟨(mem_inter.mp e).1,(mem_slots.mp (mem_inter.mp e).2).2⟩

theorem Wins.first (h : Wins S B x) (a : y ∈ S) (b : y.2 ∈ B) (l : y.1 ≤ x.1) : y = x := by
  have e : y ∈ S ∩ slots (x.1+1) B :=
    mem_inter.mpr ⟨a, mem_slots.mpr ⟨Nat.lt_succ_of_le l,b⟩⟩
  rw [h] at e
  exact mem_singleton.mp e

/-- Two neighbourhoods that see each other's winners agree. -/
theorem Wins.agree (h : Wins S B x) (g : Wins S C y) (b : y.2 ∈ B) (c : x.2 ∈ C) : x = y := by
  rcases le_total x.1 y.1 with l|l
  · exact g.first h.mem.1 c l
  exact (h.first g.mem.1 b l).symm

theorem Wins.unique (h : Wins S B x) (g : Wins S B y) : x = y :=
  h.agree g g.mem.2 h.mem.2

theorem win_bound (v : Valid A p) (s : B ⊆ A)
    (lo : 0 ≤ 1-δ) (small : ∑ i ∈ B, p i ≤ δ) (m : x ∈ slots n B) :
    p x.2 * (1-δ)^(x.1+1) ≤ avg (slots n A) (rate p)
      (fun S => if S ∩ slots (x.1+1) B = {x} then 1 else 0) := by
  obtain ⟨l,b⟩ := mem_slots.mp m
  have prod : (∏ j ∈ slots (x.1+1) B, (1-rate p j)) = (∏ i ∈ B, (1-p i))^(x.1+1) := by
    rw [slots,prod_product]
    simp [rate]
  apply le_trans _ (sole_lower (slots_mono l s) (valid_slots v)
    (mem_slots.mpr ⟨Nat.lt_succ_self _,b⟩ : x ∈ slots (x.1+1) B))
  rw [prod]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ lo ((sub_le_sub_left small 1).trans (all_tails (v.sub s))) _) (v _ (s b)).1

end
end AHC.Local
