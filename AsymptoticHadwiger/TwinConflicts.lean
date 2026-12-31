import AsymptoticHadwiger.CopyExclusions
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

def omitFor (v : ℕ) :=
  ((conflicts d v (profile d L v) ∪ (d.O \ C)) ∪ c.excluded v) ∪ c'.excluded v

def forbidden (v : ℕ) := c.omitFor c' v ∪ (c.family ∪ c'.family)

theorem avoid : conflicts d v (profile d L v) ⊆ c.forbidden c' v :=
  subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))

theorem eligible_both (t : w ∈ neighbours d v) (outside : w ∉ c.forbidden c' v) :
    c.eligible v w ∧ c'.eligible v w := by
  obtain ⟨b,g⟩ := notMem_union.mp outside
  obtain ⟨l,r⟩ := notMem_union.mp g
  obtain ⟨x,r'⟩ := notMem_union.mp b
  obtain ⟨m,l'⟩ := notMem_union.mp x
  have wc : w ∈ C := by_contra fun no =>
    (notMem_union.mp m).2 (mem_sdiff.mpr ⟨(mem_neighbours.mp t).1,no⟩)
  exact ⟨c.allowed wc l' l,c'.allowed wc r' r⟩

theorem charge :
    (∑ i ∈ c.forbidden c' v, due p d i) ≤
      ((c.omitFor c' v).card:ℝ) + (c.family ∪ c'.family).card / p.L := by
  obtain ⟨F,U,_,ext⟩ := c.space.space
  have sub := union_subset c.family_sub c'.family_sub
  have b : (∑ i ∈ c.family ∪ c'.family, due p d i) = (c.family ∪ c'.family).card / p.L := by
    rw [sum_congr (s₂:=c.family ∪ c'.family) (f:=due p d) (g:=fun _ => 1/p.L) rfl
      (fun i m => if_neg (show i ∉ d.L from ext.off (sub m))),sum_const,nsmul_eq_mul]
    ring
  have o : (∑ i ∈ c.omitFor c' v, due p d i) ≤ ((c.omitFor c' v).card:ℝ) := by
    have h (i) (_ : i ∈ c.omitFor c' v) : due p d i ≤ 1 := by
      unfold due
      split
      · exact le_rfl
      exact div_le_self zero_le_one (by linarith [p.hl])
    simpa using sum_le_sum h
  apply le_trans _ (add_le_add o b.le)
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => (due_pos p d i).le)

end ReturnCopy
end
end AHC.State.Sample
