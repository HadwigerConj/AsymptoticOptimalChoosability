import AsymptoticHadwiger.ContractionLoss

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {a b c : V}

def budget (t : ℕ) := quota (t+1) + t

/-- A capped version of the bipartite estimate, using the
identification argument of Norin and Postle, Theorem 3.2. -/
theorem Family.bipartite [Fintype V] (h : Family G (A ∪ B) P) (off : Disjoint A B)
    (minor : HadAtMost G t) (ht : 0 < t) :
    ∑ x ∈ A, excess t (links G P B x).card ≤ budget t * B.card := by
  induction B using Finset.strongInductionOn generalizing A P with
  | _ B ih =>
    by_cases big : ∃ a ∈ A, t < (links G P B a).card
    · obtain ⟨a,ha,large⟩ := big
      have sub : links G P B a ⊆ B := filter_subset _ _
      obtain ⟨b,m,c,n,ne,few⟩ := h.few_shared minor ht subset_union_left
        (sub.trans subset_union_right) (off.mono_right sub) large
      obtain ⟨hb,ab⟩ := mem_filter.mp m
      obtain ⟨hc,ac⟩ := mem_filter.mp n
      obtain ⟨Q,H,inc,p⟩ := h.merge off ha hb hc ne ab ac
      have step := ih _ (erase_ssubset hc) H
        (off.mono (erase_subset _ _) (erase_subset _ _))
      calc
        _ ≤ _ := total_loss ha hb ne inc p t
        _ ≤ budget t * (B.erase c).card + quota (t+1) + t :=
          Nat.add_le_add_right (Nat.add_le_add step few.le) _
        _ = _ := by
          rw [add_assoc,← show budget t = quota (t+1) + t from rfl,← Nat.mul_succ,Nat.succ_eq_add_one,
            card_erase_add_one hc]
    push Not at big
    have z : ∀ x ∈ A, excess t (links G P B x).card = 0 :=
      fun x m => by simp [excess,Nat.sub_eq_zero_of_le (big x m)]
    rw [sum_eq_zero z]
    exact Nat.zero_le _
end
end AHC.Levels
