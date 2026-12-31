import AsymptoticHadwiger.SharedBranches
import AsymptoticHadwiger.MergeBranches

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {a b c : V}

def links (G : SimpleGraph V) (P : V → Set V) (B : Finset V) (x : V) :=
  B.filter (Link G P x)

/-- Truncate the excess above t, so deleting the centre costs
at most t even if the branch has arbitrarily many neighbours. -/
def excess (t d : ℕ) := min t (d-t)

theorem loss (hb : b ∈ B) (ne : b ≠ c)
    (inc : ∀ x ∈ B.erase c, P x ⊆ Q x) (p : P c ⊆ Q b) (q : P x ⊆ Q x) (m : x ∈ A) :
    excess t (links G P B x).card ≤ excess t (links G Q (B.erase c) x).card +
      (if x ∈ shared G P A b c then 1 else 0) := by
  let L := links G P B x
  let R := links G Q (B.erase c) x
  have sub : L.erase c ⊆ R := by
    intro i hi
    obtain ⟨e,h⟩ := mem_erase.mp hi
    obtain ⟨v,w⟩ := mem_filter.mp h
    have u := mem_erase.mpr ⟨e,v⟩
    exact mem_filter.mpr ⟨u,w.enlarge q (inc i u)⟩
  change excess t L.card ≤ excess t R.card + _
  unfold excess
  by_cases h : c ∈ L
  · have d := card_erase_add_one h
    by_cases k : Link G P x b
    · rw [if_pos (show x ∈ shared G P A b c from mem_filter.mpr ⟨m,k,(mem_filter.mp h).2⟩)]
      have z := card_le_card sub
      omega
    have miss : b ∉ L.erase c := fun e => k (mem_filter.mp (mem_erase.mp e).2).2
    have v : b ∈ R := mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hb⟩,(mem_filter.mp h).2.enlarge q p⟩
    have z := card_le_card (insert_subset v sub)
    rw [card_insert_of_notMem miss] at z
    omega
  rw [erase_eq_of_notMem h] at sub
  have z := card_le_card sub
  omega

theorem total_loss (ha : a ∈ A) (hb : b ∈ B) (ne : b ≠ c)
    (inc : ∀ x ∈ A.erase a ∪ B.erase c, P x ⊆ Q x) (p : P c ⊆ Q b) (t : ℕ) :
    ∑ x ∈ A, excess t (links G P B x).card ≤
      (∑ x ∈ A.erase a, excess t (links G Q (B.erase c) x).card) +
      (shared G P A b c).card + t := by
  rw [← sum_erase_add _ _ ha]
  apply Nat.add_le_add _ (min_le_left _ _)
  have n : ∑ x ∈ A.erase a, (if x ∈ shared G P A b c then 1 else 0) ≤
      (shared G P A b c).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact card_le_card (fun _ e => (mem_filter.mp e).2)
  refine le_trans ?_ (add_le_add_right n _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun x m => loss hb ne (fun y u => inc _ (mem_union_right _ u))
    p (inc _ (mem_union_left _ m)) (mem_erase.mp m).2
end
end AHC.Levels
