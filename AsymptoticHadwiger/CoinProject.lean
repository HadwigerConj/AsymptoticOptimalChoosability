import AsymptoticHadwiger.LocalCoins
import AsymptoticHadwiger.CoinSample

namespace AHC.Coin
open Finset
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β] {A B : Finset α} {p q : α → ℝ}

theorem avg_union (h : Disjoint A B) (p : α → ℝ) (f : Finset α → ℝ) :
    avg (A ∪ B) p f = avg A p (fun S => avg B p (fun T => f (S ∪ T))) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i A n ih =>
    obtain ⟨b,d⟩ := disjoint_insert_left.mp h
    rw [insert_union, avg_insert (show i ∉ A ∪ B by simp [n,b]),
      avg_insert n,ih d,ih d]
    simp only [insert_union]

theorem avg_map (A : Finset α) (e : α ↪ β) (p : β → ℝ) (f : Finset β → ℝ) :
    avg (A.map e) p f = avg A (p ∘ e) (fun S => f (S.map e)) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i A n ih =>
    rw [map_insert,avg_insert (by simpa),avg_insert n,ih,ih]
    simp only [map_insert,Function.comp_apply]

def pull (A : Finset α) (e : α ↪ β) (U : Finset β) :=
  A.filter fun x => e x ∈ U

theorem pull_map (e : α ↪ β) (s : B ⊆ A) : pull A e (B.map e) = B := by
  ext x
  simp only [pull,mem_filter,mem_map',and_iff_right_iff_imp]
  exact fun m => s m

theorem avg_pull {I : Finset β} {e : α ↪ β} (s : A.map e ⊆ I)
    (p : β → ℝ) (f : Finset α → ℝ) :
    avg I p (fun U => f (pull A e U)) = avg A (p ∘ e) f := by
  have eq : ∀ U : Finset β, pull A e U = pull A e (U ∩ A.map e) := by
    intro U
    ext x
    simp [pull]
    exact fun h _ => h
  calc
    _ = avg I p (fun U => f (pull A e (U ∩ A.map e))) :=
      avg_eq (fun _ _ => rfl) (fun U _ => congrArg f (eq U))
    _ = avg (A.map e) p (fun U => f (pull A e U)) :=
      Local.restrict s p (fun U => f (pull A e U))
    _ = _ := by
      rw [avg_map]
      exact avg_eq (fun _ _ => rfl) (fun U m => congrArg f (pull_map e m))

end
end AHC.Coin
