import AsymptoticHadwiger.ReserveAssignments
namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι R : Type} {D : Finset ι} {S U X : Finset V}
  {G J : SimpleGraph V} {k t n : ℕ} {σ ξ γ C ε : ℝ}
open Records
variable [DecidableEq V] {B : Finset V} {N : V → Finset V} {M : Finset (Finset V)}

def Dense (G : SimpleGraph V) (S : Finset V) (t : ℕ) (γ : ℝ) :=
  ∀ v ∈ S, ((missing G S v).card:ℝ) ≤ (t:ℝ)^(1-γ)

def before (B : Finset V) (time : V → ℕ) (x : V) :=
  B.filter fun y => time y < time x

/-- The creation graphs and creation order need only be stored
for the reserves that remain. -/
structure History (U B : Finset V) (N : V → Finset V) (k t : ℕ) (γ σ : ℝ) where
  time : V → ℕ
  distinct : Set.InjOn time ↑B
  atBirth : V → SimpleGraph V
  support : ∀ x ∈ B, ∀ u v, (atBirth x).Adj u v → u ∈ U
  sub : ∀ x ∈ B, N x ⊆ U
  size : ∀ x ∈ B, (N x).card ≤ 2*t
  still : ∀ x ∈ B, ∀ y ∈ B, time x ≤ time y → Dense (atBirth y) (N x) t γ
  fails : ∀ x ∈ B, ¬ Enough (atBirth x) U (before B time x) N (N x) k (σ*t)

namespace History

theorem ordered (h : History U B N k t γ σ) :
    ∃ f : Fin B.card → V, (∀ i, f i ∈ B) ∧ StrictMono (fun i => h.time (f i)) := by
  let A := B.image h.time
  have size : A.card = B.card := card_image_of_injOn h.distinct
  have exists_pre (i : Fin B.card) : ∃ x ∈ B, h.time x = A.orderEmbOfFin size i :=
    mem_image.mp (A.orderEmbOfFin_mem size i)
  choose f mem eq using exists_pre
  refine ⟨f,mem,?_⟩
  intro i j lt
  change h.time (f i) < h.time (f j)
  rw [eq,eq]
  exact (A.orderEmbOfFin size).strictMono lt

/-- Pass to any subfamily of the surviving reserves, allowing
the upper set to grow by isolated vertices of the creation graphs. -/
def restrict (h : History U B N k t γ σ)
    {W F : Finset V} {P : V → Finset V} (sm : F ⊆ B) (agree : ∀ x ∈ F, P x = N x)
    (inc : U ⊆ W) :
    History W F P k t γ σ where
  time := h.time
  distinct := h.distinct.mono sm
  atBirth := h.atBirth
  support x m u v e := inc (h.support x (sm m) u v e)
  sub x m := by rw [agree x m]; exact (h.sub x (sm m)).trans inc
  size x m := by rw [agree x m]; exact h.size x (sm m)
  still x m y n z := by rw [agree x m]; exact h.still x (sm m) y (sm n) z
  fails := by
    intro x m ok
    rw [agree x m] at ok
    apply h.fails x (sm m)
    intro A parts
    have prior : reserves (before F h.time x) P A ⊆ reserves (before B h.time x) N A := by
      intro y e
      obtain ⟨b,E,u,r⟩ := mem_filter.mp e
      obtain ⟨f,a⟩ := mem_filter.mp b
      rw [agree y f] at r
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨sm f,a⟩,E,u,r⟩
    have other : outside (h.atBirth x) W (N x) A ⊆ outside (h.atBirth x) U (N x) A := by
      intro y e
      obtain ⟨b,E,u,r⟩ := mem_filter.mp e
      obtain ⟨w,mw⟩ := (parts.parts E u).2.1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h.support x (sm m) y w (r w mw),(mem_sdiff.mp b).2⟩,E,u,r⟩
    apply (ok A parts).trans
    exact add_le_add_left (add_le_add (Nat.cast_le.mpr (card_le_card prior))
      (Nat.cast_le.mpr (card_le_card other))) _
end History
end
end AHC.Levels
