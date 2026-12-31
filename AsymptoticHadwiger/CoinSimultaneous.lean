import AsymptoticHadwiger.CoinCopies

namespace AHC.Coin
open Finset
noncomputable section
open scoped Classical
variable {α β γ : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
  {E D : Finset α → Prop} {f g : Finset α → ℝ}

namespace Copies
variable {V : Type} {A : Finset β} {j k : β}
  {D₀ : V → Finset α → Prop} {scope : V → Finset α} {L : V → Finset β} {q : ℝ}

variable [Fintype V]

/-- Each vertex tests its own list of independent repetitions.
Different vertices may share repetitions. -/
theorem simultaneous {near : V → Finset V} {κ : ℝ}
    (v : Valid I p) (inc : ∀ x, L x ⊆ A)
    (s : ∀ x, scope x ⊆ I) (r : ∀ x, Reads I (scope x) (D₀ x))
    (d : ∀ x y, y ∉ near x → Disjoint (scope x) (scope y))
    (nn : 0 ≤ κ) (small : κ < 1) (few : ∀ x, ((near x).card:ℝ)*κ ≤ 1/2)
    (low : ∀ x, prob I p (D₀ x) ≤ q/2)
    (rare : ∀ x, Real.exp (-(q*(L x).card)/8) ≤ κ/2) :
    ∃ S : β → Finset α, (∀ j, S j ⊆ I) ∧
      ∀ x, (∑ j ∈ L x, flag (D₀ x (S j))) ≤ q*(L x).card := by
  let E := fun x => fails I (D₀ x) (L x) q
  have h : Sparsity (A ×ˢ I) (p ∘ Prod.snd) E (fun x => A ×ˢ scope x) near κ := by
    refine ⟨valid v A,nn,small,?_,fun x => depends (inc x) (r x) q,?_,few,
      fun x => (failure (inc x) v (r x) (s x) (low x)).trans (rare x)⟩
    · intro x z m
      obtain ⟨a,b⟩ := mem_product.mp m
      exact mem_product.mpr ⟨a,s x b⟩
    intro x y n
    exact disjoint_left.mpr fun _ a b => disjoint_left.mp (d x y n)
      (mem_product.mp a).2 (mem_product.mp b).2
  obtain ⟨U,_,w⟩ := h.local_lemma
  exact ⟨fun j => pull I (tag α j) U,fun _ => filter_subset _ _,fun x => le_of_not_gt (w x)⟩

end Copies
end
end AHC.Coin
