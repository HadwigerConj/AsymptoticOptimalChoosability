import AsymptoticHadwiger.MaximumLevelMass

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι : Type} [Fintype V] {l l' : V → ℕ} {S T : Finset V}
  {j q : ℕ} {x : V} {c M : ℝ}

variable [Fintype ι] {r : ι → Rule V c}

theorem Supported.level_le (h : Supported r l) (hc : 2 ≤ c)
    (small : c⁻¹ + ∑ i, (r i).cost < 1) (x : V) : l x ≤ Fintype.card V := by
  have pc : 0 < c := by linarith
  have m : 1 ≤ ((upper l (l x)).card:ℝ) := by
    exact_mod_cast (show 1 ≤ (upper l (l x)).card from
      card_pos.mpr ⟨x,mem_upper.mpr le_rfl⟩)
  apply Nat.cast_le (α:=ℝ) |>.mp
  calc
    (l x:ℝ) ≤ 2^(l x) := by exact_mod_cast (Nat.lt_two_pow_self (n:=l x)).le
    _ ≤ c^(l x) := by gcongr
    _ ≤ mass c l (l x) := le_mul_of_one_le_right (by positivity) m
    _ ≤ _ := h.mass_le pc small (l x)

/-- Simultaneously satisfy all promotion rules by maximising the
sum of the levels among assignments supported by the rules. -/
theorem simultaneous (r : ι → Rule V c) (hc : 2 ≤ c)
    (small : c⁻¹ + ∑ i, (r i).cost < 1) :
    ∃ l, ∀ i j, 0 < j → (r i).done l j := by
  let assignments : Finset (V → ℕ) :=
    (Fintype.piFinset (fun _ => range (Fintype.card V + 1))).filter (Supported r)
  have belongs {f : V → ℕ} (ok : Supported r f) : f ∈ assignments :=
    mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x =>
      mem_range.mpr (Nat.lt_succ_of_le (ok.level_le hc small x)),ok⟩
  have ne : assignments.Nonempty := ⟨_,belongs (supported_zero r)⟩
  obtain ⟨l,m,maximal⟩ := exists_max_image assignments (fun f => ∑ x, f x) ne
  have h : Supported r l := (mem_filter.mp m).2
  refine ⟨l,?_⟩
  intro i j pos
  by_contra fail
  obtain ⟨l',ok,lt⟩ := h.improve pos i fail
  exact lt.not_ge (maximal l' (belongs ok))
end
end AHC.Levels
