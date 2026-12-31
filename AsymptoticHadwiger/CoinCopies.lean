import AsymptoticHadwiger.CoinChernoff
import AsymptoticHadwiger.CoinLocalLemma

namespace AHC.Coin
open Finset
noncomputable section
open scoped Classical
variable {α β γ : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
  {E D : Finset α → Prop} {f g : Finset α → ℝ}

namespace Copies
variable {V : Type} {A : Finset β} {j k : β}
  {D₀ : V → Finset α → Prop} {scope : V → Finset α} {L : V → Finset β} {q : ℝ}

def tag (α : Type) (j : β) : α ↪ β × α :=
  ⟨fun x => (j,x),fun _ _ e => (Prod.mk.inj e).2⟩

omit [DecidableEq α] in
theorem sub (a : j ∈ A) (s : J ⊆ I) : J.map (tag α j) ⊆ A ×ˢ I := by
  intro z m
  obtain ⟨x,h,rfl⟩ := mem_map.mp m
  exact mem_product.mpr ⟨a,s h⟩

omit [DecidableEq α] in
theorem valid (v : Valid I p) (A : Finset β) :
    Valid (A ×ˢ I) (p ∘ Prod.snd) := fun z h => v z.2 (mem_product.mp h).2

theorem reads (r : Reads I J E) (A : Finset β) (j : β) :
    Reads (A ×ˢ I) (J.map (tag α j)) (fun U => E (pull I (tag α j) U)) := by
  intro S T _ _ e
  apply r _ _ (filter_subset _ _) (filter_subset _ _)
  intro x m
  simp only [mem_filter,e _ (mem_map_of_mem (tag α j) m)]

omit [DecidableEq α] in
theorem apart (n : j ≠ k) (I : Finset α) :
    Disjoint (I.map (tag α j)) (I.map (tag α k)) := by
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨x,_,rfl⟩ := mem_map.mp a
  obtain ⟨y,_,e⟩ := mem_map.mp b
  exact n (Prod.mk.inj e.symm).1

def fails (I : Finset α) (E : Finset α → Prop) (A : Finset β) (q : ℝ)
    (U : Finset (β × α)) := q*A.card < ∑ j ∈ A, flag (E (pull I (tag α j) U))

theorem failure {B : Finset β} (s : B ⊆ A) (v : Valid I p) (r : Reads I J E)
    (u : J ⊆ I) (e : prob I p E ≤ q/2) :
    prob (A ×ˢ I) (p ∘ Prod.snd) (fails I E B q) ≤ Real.exp (-(q*B.card)/8) := by
  refine chernoff (bad := fun j U => E (pull I (tag α j) U)) (valid v A)
    (fun j m => sub (s m) u) (fun j _ => reads r A j)
    (fun _ _ _ _ n => apart n J) ?_
  intro j m
  unfold prob
  rw [avg_pull (sub (s m) (Subset.rfl : I ⊆ I)) (p ∘ Prod.snd) (fun S => flag (E S))]
  exact e

theorem depends {B : Finset β} (s : B ⊆ A) (r : Reads I J E) (q : ℝ) :
    Reads (A ×ˢ I) (A ×ˢ J) (fails I E B q) := by
  intro S T u v e
  unfold fails
  congr 1
  exact sum_congr rfl fun j m =>
    congrArg flag (reads r A j S T u v fun _ n => e _ (sub (s m) Subset.rfl n))

end Copies
end
end AHC.Coin
