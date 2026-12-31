import AsymptoticHadwiger.RootDemand
import AsymptoticHadwiger.LocalDistribution

namespace AHC.Schedule
open Finset Levels Local Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {V : Type} [Fintype V] [DecidableEq V]
  {G F J : SimpleGraph V} {l : V → ℕ} {D t q d : ℕ} {x v : V} {X Y S H : Finset V}
  {K : ℝ}

open Earlier
variable {a L : ℝ} {W : Finset (V → ℝ)}


def possible (G : SimpleGraph V) (l : V → ℕ) (t q : ℕ) (v : V) :=
  i ∈ u.usable G l t v ∧ l v + u.delay i ≤ q ∧ q ≤ l v + u.B i

/-- The data needed to round in one cell for either list colouring
bound. The weights are fixed before the time assignment. -/
structure CellLaw (G : SimpleGraph V) (l : V → ℕ) (t q : ℕ) (L : ℝ)
    (X : Finset V) (W : Finset (V → ℝ)) : Prop where
  weights : ∀ w ∈ W, (∀ v ∈ X, 0 ≤ w v ∧ w v ≤ 2) ∧ (∑ v ∈ X, w v) ≤ 3*t
  count : log ((W.card:ℝ)+2) ≤ (t:ℝ)^(1-9*u.r i/500)
  draw : ∀ Y ⊆ X, (∀ v ∈ Y, u.possible i G l t q v) →
    ∀ ψ : ℝ, u.φ i*(log t)^(-2/u.ξ) ≤ ψ → Tokens.Sampled X Y W t u.ξ ψ →
    ∀ {C : Type} [DecidableEq C] (P : V → Finset C),
      (∀ v ∈ Y, u.need G l t q L v*ψ ≤ ((P v).card:ℝ)) →
      ∀ j : C, Distribution G ⌈(t:ℝ)^(2*u.η i)⌉₊ (Y.filter fun v => j ∈ P v)
        (fun v => (1+10*u.ξ)/((P v).card:ℝ)) ∧
        ∀ v ∈ Y, (if j ∈ P v then (1+10*u.ξ)/((P v).card:ℝ) else 0) ≤
          (t:ℝ)^(-1+u.β i)

theorem eta_eq : scaleExponent u.ξ (u.r i) = u.η i := by
  unfold scaleExponent η
  ring

theorem with_roots (transfer : TransferInput L a) (low : 2 ≤ L) (high : L ≤ 11/5)
    (int : ∃ K : ℕ, u.ξ*K = 1) (gap : u.ξ/10000000000 < a) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {l : V → ℕ} {q : ℕ} {X H : Finset V}, HadAtMost G t →
      (X.card:ℝ) ≤ (t:ℝ)^(1+u.η i) → X ⊆ H → (∀ x ∈ X, l x ≤ q) →
      u.Roots i G l q t H → ∃ W, u.CellLaw i G l t q L X W := by
  have tiny : u.ξ < 1/100000000 := by linarith only [u.small]
  filter_upwards [Tokens.local_distribution transfer low high u.pos tiny int gap
      (u.r_pos i) (u.r_le i) (u.φ_pos i) (u.c_pos i),u.neighbour_error i,
    eventually_gt_atTop (1:ℕ)] with t law err ht
  intro V _ _ G l q X H minor size inc below R
  have tp := zero_lt_one.trans ht
  have off : Disjoint X (upper l (q+1)) := disjoint_left.mpr fun x e m =>
    (below x e).not_gt (mem_upper.mp m)
  have up : upper l (q+u.H i) ⊆ upper l (q+1) := by
    intro y m
    have a := mem_upper.mp m
    have := u.H_min i
    exact mem_upper.mpr (by omega)
  let N := R.minor
  obtain ⟨S,s,card⟩ := exists_subset_card_eq
    (show min t (R.roots.card-⌈u.ξ^2*t⌉₊) ≤ R.roots.card from
      (min_le_right _ _).trans (Nat.sub_le _ _))
  rw [u.eta_eq i] at law
  obtain ⟨W,w,c,e⟩ := law (N.restore X) X S R.roots (N.restored_had off minor tp)
    size (off.symm.mono_left (R.sub.trans up)) (N.sparse R.dense X) (N.common off R.common) s card
  refine ⟨W,w,c,?_⟩
  intro Y sub ok ψ hψ samp C _ P len j
  have lg : 0 < log t := log_pos (by exact_mod_cast ht)
  have hp := u.φ_pos i
  have nn : 0 ≤ ψ := le_trans (by positivity) hψ
  have req (v : V) (m : v ∈ Y) :
      (L*Earlier.allowance (N.restore X) S L t v+100*u.ξ)*ψ*t ≤ ((P v).card:ℝ) := by
    rw [N.allowance off (s.trans R.sub) (sub m),mul_right_comm _ ψ]
    obtain ⟨a,b,d⟩ := ok v m
    exact (mul_le_mul_of_nonneg_right
      (R.need (L:=L) (by linarith only [low]) tp s card (inc (sub m)) a b d err) nn).trans (len _ m)
  obtain ⟨g,b⟩ := e Y sub ψ hψ samp P req j
  exact ⟨N.distribution off ((filter_subset _ Y).trans sub) g,b⟩

end
end AHC.Schedule
