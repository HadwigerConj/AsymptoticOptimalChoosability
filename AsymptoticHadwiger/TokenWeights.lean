import AsymptoticHadwiger.ContainerAlgorithm
import AsymptoticHadwiger.EarlierBound
namespace AHC.Tokens
open Finset Containers Earlier
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X Y I : Finset V}
  {U C T : Finset (V × ℕ)} {A : Finset (Finset (V × ℕ))}
  {m t : ℕ} {q r : ℝ} {y : V → ℝ} {v : V}


def val (m : ℕ) (a : V × ℕ) : ℝ := (a.2:ℝ)/(m:ℝ)^2

def tokens (m : ℕ) (X : Finset V) :=
  (X ×ˢ range (m^2+1)).filter fun a => 2/(m:ℝ) < val m a

def heavy (G : SimpleGraph V) (m : ℕ) (U : Finset (V × ℕ)) :=
  U.powerset.filter fun (T : Finset (V × ℕ)) => T.card ≤ m ∧ Set.InjOn (Prod.fst : V × ℕ → V) ↑T ∧
    G.IsIndepSet ↑(T.image Prod.fst) ∧ 1 < ∑ a ∈ T, val m a

@[simp] theorem mem_heavy : T ∈ heavy G m U ↔ T ⊆ U ∧ T.card ≤ m ∧
    Set.InjOn (Prod.fst : V × ℕ → V) ↑T ∧ G.IsIndepSet ↑(T.image Prod.fst) ∧ 1 < ∑ a ∈ T, val m a := by
  simp [heavy]

theorem edges (G : SimpleGraph V) (m : ℕ) (U : Finset (V × ℕ)) :
    ∀ E ∈ heavy G m U, E ⊆ U ∧ E.Nonempty ∧ E.card ≤ m := by
  intro E e
  obtain ⟨s,c,_,_,w⟩ := mem_heavy.mp e
  refine ⟨s,?_,c⟩
  by_contra! zero
  norm_num [zero] at w

omit [DecidableEq V] in
theorem token_count (m : ℕ) (X : Finset V) :
    (tokens m X).card ≤ X.card * (m^2+1) :=
  (card_filter_le _ _).trans (by rw [card_product,card_range])

omit [DecidableEq V] in
theorem value_limit (a : V × ℕ) (h : a ∈ tokens m X) :
    2/(m:ℝ) < val m a ∧ val m a ≤ 1 := by
  obtain ⟨mem,gt⟩ := mem_filter.mp h
  have e : a.2 ≤ m^2 := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp mem).2)
  refine ⟨gt,?_⟩
  exact div_le_one_of_le₀ (by exact_mod_cast e) (sq_nonneg _)

def fibre (C : Finset (V × ℕ)) (v : V) := C.filter fun a => a.1 = v

def best (m : ℕ) (C : Finset (V × ℕ)) (v : V) : V × ℕ :=
  if h : (fibre C v).Nonempty then (exists_max_image _ (val m) h).choose else (v,0)

def weight (m : ℕ) (C : Finset (V × ℕ)) (v : V) := val m (best m C v)

theorem winner (h : (fibre C v).Nonempty) (m : ℕ) :
    best m C v ∈ C ∧ (best m C v).1 = v ∧
    ∀ a ∈ fibre C v, val m a ≤ weight m C v := by
  unfold weight best
  rw [dif_pos h]
  obtain ⟨b,k⟩ := (exists_max_image _ (val m) h).choose_spec
  exact ⟨(mem_filter.mp b).1,(mem_filter.mp b).2,k⟩

@[simp] theorem fst_best (m : ℕ) (C : Finset (V × ℕ)) (v : V) :
    (best m C v).1 = v := by
  by_cases h : (fibre C v).Nonempty
  · exact (winner h m).2.1
  simp [best,h]

theorem best_inj (m : ℕ) (C : Finset (V × ℕ)) : Function.Injective (best m C) :=
  Function.LeftInverse.injective (g:=Prod.fst) (fst_best m C)

theorem missing (m : ℕ) (h : ¬(fibre C v).Nonempty) : weight m C v = 0 := by
  simp [weight,best,h,val]

theorem weight_range (sub : C ⊆ tokens m X) (v : V) :
    weight m C v = 0 ∨ 2/(m:ℝ) < weight m C v ∧ weight m C v ≤ 1 := by
  by_cases h : (fibre C v).Nonempty
  · exact Or.inr (value_limit _ (sub (winner h m).1))
  exact Or.inl (missing m h)
end
end AHC.Tokens
