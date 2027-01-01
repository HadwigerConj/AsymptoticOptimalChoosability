import AsymptoticHadwiger.ErrorTokens
import AsymptoticHadwiger.ErrorCover
import AsymptoticHadwiger.ErrorRoots

/-! The cell distributions for the finite schedule. -/
namespace AHC.Schedule
open Finset Levels Local Real Earlier AHC.Quantitative
noncomputable section
open scoped Classical
variable {H₀ a L : ℝ} {t : ℕ} (u : Schedule) (i : Fin u.L)

theorem with_roots_finite (transfer : WeightedAt L a u.ξ t) (low : 2 ≤ L) (high : L ≤ 11/5)
    (int : ∃ K : ℕ, u.ξ*K = 1) (gap : u.ξ/10000000000 < a)
    (s₀ : AHC.Quantitative.Scales H₀ u) (B₀ : Budget H₀ t) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {l : V → ℕ} {q : ℕ} {X H : Finset V}, HadAtMost G t →
      (X.card:ℝ) ≤ (t:ℝ)^(1+u.η i) → X ⊆ H → (∀ x ∈ X, l x ≤ q) →
      u.Roots i G l q t H → ∃ W, u.CellLaw i G l t q L X W := by
  have tiny : u.ξ < 1/100000000 := by linarith only [u.small]
  have err := u.neighbour_error_finite i s₀ B₀
  have ht : 1 < t := B₀.two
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
  have law := Tokens.local_distribution_finite transfer low high u.pos tiny int gap
    (u.r_pos i) (u.r_le i) (u.φ_pos i) (u.c_pos i) B₀ s₀.xi (s₀.ratio i) (s₀.share i) (s₀.c i)
    (N.restore X) X S R.roots (N.restored_had off minor tp)
  rw [u.eta_eq i] at law
  obtain ⟨W,w,c,e⟩ := law size (off.symm.mono_left (R.sub.trans up)) (N.sparse R.dense X) (N.common off R.common) s card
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

namespace AHC.Quantitative
open Finset Levels Local Real Schedule
open scoped Classical
variable {x : ℝ} {t : ℕ} {u : Schedule}

theorem cell_input (p : Parameters x u) (hx : (10:ℝ)^30 ≤ x)
    (ht : tower 6 (x^1000) ≤ (t:ℝ)) (m : LocalDual x t) : CellInput x u t := by
  have xp : 1200 ≤ x := by linarith
  have s := p.scales hx
  have B := budget hx ht
  have sk := (cell_radius s).add (s.num 1)
  obtain ⟨lo,hi⟩ := coeff_range xp
  have weighted : WeightedAt (coeff x) (alpha x) u.ξ t := by
    intro V _ _ G A E i _ w dual
    exact (m V G A E i w dual).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right u.pos.le) (Nat.cast_nonneg _))
  intro V _ _ G l D d minor level rad i q X h
  obtain ⟨⟨x,m,a⟩,size,short⟩ := h
  let H := ball (u.ambient i G l q) d x
  have sub : X ⊆ H := fun y n => mem_ball.mpr (short x m y n)
  have below (y : V) (n : y ∈ H) := (u.ambient_ball i a n).1
  obtain ⟨R⟩ := u.roots_finite i sk.pos s B sk level (u.ambient_sub i) rad below
  exact u.with_roots_finite i weighted lo hi (p.integral xp) (p.small xp) s B minor size sub (fun y n => below y (sub n)) R

end AHC.Quantitative
