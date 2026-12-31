import AsymptoticHadwiger.Coins

namespace AHC.Coin
open Finset
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β] {A B : Finset α} {p q : α → ℝ}

theorem avg_eq {f g : Finset α → ℝ} (h : ∀ x ∈ A, p x = q x)
    (e : ∀ S ⊆ A, f S = g S) : avg A p f = avg A q g := by
  apply sum_congr rfl
  intro S m
  rw [e S (mem_powerset.mp m)]
  congr 1
  exact prod_congr rfl fun i n => by rw [h i n]

/-- To sample a finite law, take the next atom with probability equal
to its mass divided by the remaining mass. A zero-mass branch returns
an allowed default value. -/
theorem sample (A : Finset α) (μ : α → ℝ) (nn : ∀ x, 0 ≤ μ x)
    {R : α → Prop} {d : α} (hd : R d) (ok : ∀ x, μ x ≠ 0 → R x) :
    ∃ (p : α → ℝ) (g : Finset α → α), Valid A p ∧ (∀ S, R (g S)) ∧
      ∀ f : α → ℝ, (∑ x ∈ A, μ x)*avg A p (fun S => f (g S)) =
        ∑ x ∈ A, μ x*f x := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,fun _ => d,fun _ h => by simp at h,fun _ => hd,fun _ => by simp⟩
  | @insert i A hi ih =>
    obtain ⟨p,g,v,s,l⟩ := ih
    let m := ∑ x ∈ A, μ x
    have mn : 0 ≤ m := sum_nonneg fun x _ => nn x
    let u := μ i / (μ i + m)
    have h : (μ i+m)*u = μ i := by
      by_cases z : μ i + m = 0
      · rw [z,zero_mul]; linarith only [mn,z,nn i]
      exact mul_div_cancel₀ _ z
    let q := fun j => if j = i then u else p j
    have qi : q i = u := if_pos rfl
    have eq : ∀ j ∈ A, q j = p j := fun j a => if_neg (fun e : j = i => hi (e ▸ a))
    let a := if μ i = 0 then d else i
    let k := fun S : Finset α => if i ∈ S then a else g S
    refine ⟨q,k,?_,?_,?_⟩
    · intro j n
      rcases mem_insert.mp n with rfl|n
      · rw [qi]
        exact ⟨div_nonneg (nn _) (add_nonneg (nn _) mn),
          div_le_one_of_le₀ (le_add_of_nonneg_right mn) (add_nonneg (nn _) mn)⟩
      rw [eq j n]
      exact v j n
    · intro S
      unfold k a
      split
      · split
        · exact hd
        exact ok i (by assumption)
      exact s S
    intro f
    have e : avg A q (fun S => f (k S)) = avg A p (fun S => f (g S)) := by
      apply avg_eq eq
      intro S t
      simp [k,show i ∉ S from fun w => hi (t w)]
    have ha : μ i*f a = μ i*f i := by
      by_cases z : μ i = 0 <;> simp [z,a]
    rw [sum_insert hi,sum_insert hi,avg_insert hi,qi,e]
    simp only [k,mem_insert_self,if_true,avg_const]
    change (μ i+m)*((1-u)*avg A p (fun S => f (g S))+u*f a) = _
    rw [← l f,← ha]
    change _ = μ i*f a + m*avg A p (fun S => f (g S))
    linear_combination (f a - avg A p (fun S => f (g S))) * h

end
end AHC.Coin
