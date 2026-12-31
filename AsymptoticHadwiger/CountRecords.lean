import AsymptoticHadwiger.RecordScales
namespace AHC.Records
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {A B S U T : Finset V} {v : V} {k t n b l : ℕ}
  {σ γ C d ρ : ℝ}

open Real Filter
variable {D F K ε : ℝ}



theorem estimate (pc : 0 < C) (pd : 0 < D)
    (bp : 0 < b) (big : (t:ℝ) ≤ D*b)
    (size : 4*D*(2*D+1)*(C*D*log t)^l ≤ (t:ℝ)^ε)
    (total : n*(b*((b:ℝ)^l/2)) ≤ k*(bound C t^l*((2*t/b+1:ℕ):ℝ)*(2*t:ℝ))) :
    (n:ℝ) ≤ (t:ℝ)^ε*k := by
  have root : bound C t ≤ C*D*log t*b := by
    unfold bound
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left big pc.le) (log_natCast_nonneg _)).trans
    exact le_of_eq (by ring)
  have nn : 0 ≤ bound C t := by unfold bound; positivity
  have bins := bin_count bp big
  apply le_of_mul_le_mul_right _ (by positivity : 0 < b*((b:ℝ)^l/2))
  apply total.trans
  calc
    _ ≤ (k:ℝ)*((C*D*log t*b)^l*(2*D+1)*(2*(D*b))) := by gcongr
    _ = 4*D*(2*D+1)*(C*D*log t)^l*k*(b*((b:ℝ)^l/2)) := by
      rw [mul_pow (C*D*log t) (b:ℝ)]
      ring
    _ ≤ _ := by gcongr

variable [DecidableEq V]

/-- The degree and nonadjacency conditions, together with the two
counts in Lemma 25. The supplied rank is the order in the final graph. -/
structure Hypotheses (a : Data V n) (t k : ℕ) (σ γ C : ℝ) (scale : ℝ := √(log t)) : Prop where
  order : Set.InjOn a.rank ↑a.U
  out : ∀ v ∈ a.U, ((a.later v).card:ℝ) ≤ C*t*scale
  sub : ∀ i, a.S i ⊆ a.U
  size : ∀ i, (a.S i).card ≤ 2*t
  pieces : ∀ i, Pieces (a.M i) (a.S i) k
  dense : ∀ i, ∀ v ∈ a.S i, ((missing a.last (a.S i) v).card:ℝ) ≤ (t:ℝ)^(1-γ)
  still : ∀ i j, i ≤ j → ∀ v ∈ a.S i, ((missing (a.graph j) (a.S i) v).card:ℝ) ≤ (t:ℝ)^(1-γ)
  few : ∀ j, ((a.prior j).card:ℝ) + (a.other j).card < (a.M j).card - σ*t

/-- Lemma 25 with the larger bound C t log t on later neighbours. -/
theorem count_records_log (hs : 0 < σ) (low : 0 < γ) (high : γ < 1) (hk : 2 ≤ k)
    (pc : 0 < C) (pe : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [DecidableEq V] {n : ℕ} (a : Data V n),
      Hypotheses a t k σ γ C (log t) → (n:ℝ) ≤ (t:ℝ)^ε*a.U.card := by
  let D := 16/σ
  have pd : 0 < D := by unfold D; positivity
  filter_upwards [ready hs hk pc low high,
    overhead k (show 0 < C*D by positivity) (show 0 < 4*D*(2*D+1) by positivity) pe]
    with t cfg overhead
  intro V _ n a u
  obtain ⟨big,upper,r⟩ := cfg
  have ok : a.Valid k t (width σ t) (holes γ t) (bound C t) := by
    refine ⟨u.order,u.out,u.sub,u.size,u.pieces,
      fun i v m => Nat.le_floor (u.dense i v m),
      fun i j ij v m => Nat.le_floor (u.still i j ij v m),?_⟩
    intro i
    have z := u.few i
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith only [z,upper]
  exact estimate pc pd r.pos big overhead (ok.total r)

/-- Lemma 25. The threshold for t is independent of the ground set,
the length of the sequence, the graphs and the disjoint families. -/
theorem count_records (hs : 0 < σ) (low : 0 < γ) (high : γ < 1) (hk : 2 ≤ k)
    (pc : 0 < C) (pe : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [DecidableEq V] {n : ℕ} (a : Data V n),
      Hypotheses a t k σ γ C → (n:ℝ) ≤ (t:ℝ)^ε*a.U.card := by
  filter_upwards [count_records_log hs low high hk pc pe,log_times.eventually_ge_atTop 1]
    with t count large
  intro V _ n a h
  change 1 ≤ log (t:ℝ) at large
  have le : √(log t) ≤ log (t:ℝ) := by
    nlinarith only [Real.sq_sqrt (zero_le_one.trans large),Real.one_le_sqrt.mpr large]
  apply count a
  refine ⟨h.order,?_,h.sub,h.size,h.pieces,h.dense,h.still,h.few⟩
  exact fun v m => (h.out v m).trans (mul_le_mul_of_nonneg_left le (by positivity))
end
end AHC.Records
