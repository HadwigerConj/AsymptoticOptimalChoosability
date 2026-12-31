import AsymptoticHadwiger.CoinProject
import AsymptoticHadwiger.CoinTail

namespace AHC.Coin
open Finset
noncomputable section
open scoped Classical
variable {α β γ : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
  {E D : Finset α → Prop} {f g : Finset α → ℝ}

/-- A function of the coins in J. Only inputs contained in I matter. -/
def Reads (I J : Finset α) (F : Finset α → γ) :=
  ∀ S T, S ⊆ I → T ⊆ I → (∀ i ∈ J, i ∈ S ↔ i ∈ T) → F S = F T

omit [DecidableEq α] in
theorem Reads.comp {δ : Type} {F : Finset α → γ} (r : Reads I J F) (k : γ → δ) :
    Reads I J (fun S => k (F S)) :=
  fun S T s t e => congrArg k (r S T s t e)

theorem Reads.avg (r : Reads I J f) (h : J ⊆ I) (p : α → ℝ) :
    Coin.avg I p f = Coin.avg J p f := by
  rw [← Local.restrict h]
  exact avg_eq (fun _ _ => rfl) fun S s =>
    r S _ s (inter_subset_left.trans s) (fun i m => by simp [m])

theorem avg_independent (p : α → ℝ) (s : J ⊆ I) (r : Reads I J f)
    (t : Reads I K g) (d : Disjoint J K) :
    avg I p (fun U => f U*g U) = avg I p f * avg I p g := by
  have b : Reads I (I \ J) g := by
    intro S T u v e
    apply t _ _ u v
    intro i m
    by_cases a : i ∈ I
    · exact e i (mem_sdiff.mpr ⟨a,disjoint_left.mp d.symm m⟩)
    simp [show i ∉ S from fun k => a (u k),show i ∉ T from fun k => a (v k)]
  rw [r.avg s,b.avg sdiff_subset]
  have h : Disjoint J (I \ J) := disjoint_sdiff_self_right
  calc
    _ = avg (J ∪ (I \ J)) p (fun U => f U * g U) := by rw [union_sdiff_of_subset s]
    _ = avg J p (fun S => avg (I \ J) p (fun T => f S * g T)) := by
      rw [avg_union h]
      refine avg_eq (fun _ _ => rfl) fun S u => avg_eq (fun _ _ => rfl) fun T v => ?_
      have a := u.trans s
      have c := v.trans sdiff_subset
      have x := union_subset a c
      rw [r (S ∪ T) S x a (fun i m => by
        simp [show i ∉ T from fun n => disjoint_left.mp h m (v n)]),
        b (S ∪ T) T x c (fun i m => by
          simp [show i ∉ S from fun n => disjoint_left.mp h (u n) m])]
    _ = _ := by
      simp only [avg_mul]
      simp only [avg,← mul_assoc,← sum_mul]

theorem independent (p : α → ℝ) (s : J ⊆ I) (r : Reads I J E)
    (t : Reads I K D) (d : Disjoint J K) :
    prob I p (fun S => E S ∧ D S) = prob I p E * prob I p D := by
  unfold prob
  rw [← avg_independent p s (r.comp flag) (t.comp flag) d]
  apply avg_eq (fun _ _ => rfl)
  intro S _
  by_cases e : E S <;> simp [flag,e]

end
end AHC.Coin
