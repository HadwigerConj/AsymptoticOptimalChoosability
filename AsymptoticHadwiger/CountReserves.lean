import AsymptoticHadwiger.ReserveHistory
namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι R : Type} {D : Finset ι} {S U X : Finset V}
  {G J : SimpleGraph V} {k t n : ℕ} {σ ξ γ C ε : ℝ}
open Records
variable [DecidableEq V] {B : Finset V} {N : V → Finset V} {M : Finset (Finset V)}

open Real Filter

theorem History.bound (h : History U B N k t γ σ)
    (rank : V → ℕ) (inj : Set.InjOn rank ↑U)
    (out : ∀ v ∈ U, ((Records.next J rank U v).card:ℝ) ≤ C*t*log t)
    (dense : ∀ x ∈ B, Dense J (N x) t γ)
    (counting : ∀ {n : ℕ} (a : Data V n), Hypotheses a t k σ γ C (log t) →
      (n:ℝ) ≤ (t:ℝ)^ε*a.U.card) :
    (B.card:ℝ) ≤ (t:ℝ)^ε*U.card := by
  obtain ⟨f,inside,ord⟩ := h.ordered
  have distinct : Function.Injective f :=
    fun _ _ e => ord.injective (congrArg h.time e)
  choose parts good few using fun i => failure (h.fails _ (inside i))
  let a : Data V B.card := ⟨U,rank,J,N ∘ f,parts,h.atBirth ∘ f⟩
  apply counting a
  refine ⟨inj,out,fun i => h.sub _ (inside i),fun i => h.size _ (inside i),good,
    fun i => dense _ (inside i),fun i j le => h.still _ (inside i) _ (inside j)
      (ord.monotone le),?_⟩
  intro j
  have inc : (a.prior j).image f ⊆ reserves (before B h.time (f j)) N (parts j) := by
    intro x e
    obtain ⟨i,m,rfl⟩ := mem_image.mp e
    obtain ⟨_,lt,p⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨inside i,ord lt⟩,p⟩
  have num := card_le_card inc
  rw [card_image_of_injective _ distinct] at num
  exact lt_of_le_of_lt (add_le_add_left (Nat.cast_le.mpr num) _) (few j)

/-- Uniform bound for all completed prefixes, irrespective of the
number or times of the discarded and converted reserves. -/
theorem surviving_reserves (hs : 0 < σ) (low : 0 < γ) (high : γ < 1) (hk : 2 ≤ k)
    (pc : 0 < C) (pe : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [DecidableEq V] {U B : Finset V}
      {N : V → Finset V} {J : SimpleGraph V}, History U B N k t γ σ →
      ∀ rank : V → ℕ, Set.InjOn rank ↑U →
      (∀ v ∈ U, ((Records.next J rank U v).card:ℝ) ≤ C*t*log t) →
      (∀ x ∈ B, Dense J (N x) t γ) → (B.card:ℝ) ≤ (t:ℝ)^ε*U.card := by
  filter_upwards [count_records_log hs low high hk pc pe] with t count
  intro V _ U B N J h rank inj out dense
  exact h.bound rank inj out dense count
end
end AHC.Levels
