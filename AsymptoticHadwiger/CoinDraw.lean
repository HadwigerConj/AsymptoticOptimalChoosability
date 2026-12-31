import AsymptoticHadwiger.CoinDeviation
import AsymptoticHadwiger.CoinCopies
import AsymptoticHadwiger.CoinSample

namespace AHC.Coin
open Finset
noncomputable section
open scoped Classical
variable {α β γ : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
  {E D : Finset α → Prop} {f g : Finset α → ℝ}

open Copies
variable [Fintype α] [Fintype β] [DecidableEq β]
  {μ : α → β → ℝ} {R : α → β → Prop}

def group (β : Type) [Fintype β] (x : α) := univ.map (tag β x)

structure Draw (μ : α → β → ℝ) (R : α → β → Prop) where
  law : α × β → ℝ
  valid : Valid univ law
  pick : α → Finset (α × β) → β
  allowed : ∀ x S, R x (pick x S)
  reads : ∀ x, Reads univ (group β x) (pick x)
  expected : ∀ x (f : β → ℝ),
    avg univ law (fun S => f (pick x S)) = ∑ b, μ x b * f b

theorem draw (nn : ∀ x b, 0 ≤ μ x b) (sum : ∀ x, ∑ b, μ x b = 1)
    (ok : ∀ x b, μ x b ≠ 0 → R x b) : Nonempty (Draw μ R) := by
  have one (x : α) : ∃ (p : β → ℝ) (g : Finset β → β), Valid univ p ∧
      (∀ S, R x (g S)) ∧ ∀ f : β → ℝ,
        avg univ p (fun S => f (g S)) = ∑ b, μ x b * f b := by
    have h : ∃ b, μ x b ≠ 0 := by
      by_contra! z
      have := sum x
      simp [z] at this
    obtain ⟨b,m⟩ := h
    obtain ⟨p,g,v,r,s⟩ := sample univ _ (nn x) (ok x b m) (ok x)
    exact ⟨p,g,v,r,fun f => by simpa only [sum x,one_mul] using s f⟩
  choose law g v r e using one
  let p : α × β → ℝ := fun z => law z.1 z.2
  let z (x : α) (U : Finset (α × β)) := g x (pull univ (tag β x) U)
  refine ⟨⟨p,fun j _ => v _ _ (mem_univ j.2),z,fun x S => r x _,?_,?_⟩⟩
  · intro x S T _ _ h
    apply congrArg (g x)
    ext b
    simp only [pull,mem_filter]
    rw [h _ (mem_map_of_mem (tag β x) (mem_univ b))]
  intro x f
  exact (avg_pull (subset_univ (group β x)) p (fun S => f (g x S))).trans (e x f)

theorem Draw.separate (D : Draw μ R) {A : Finset α} {f : α → β → ℝ} {B : ℝ}
    (h : ∀ x ∈ A, ∀ y, R x y → 0 ≤ f x y ∧ f x y ≤ B) :
    Separate univ A (group β) (fun x S => f x (D.pick x S)) B :=
  ⟨fun _ _ => subset_univ _,fun x _ => (D.reads x).comp (f x),
    fun _ _ _ _ n => apart n univ,fun x m S _ => h x m _ (D.allowed x S)⟩

end
end AHC.Coin
