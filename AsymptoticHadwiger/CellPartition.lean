import AsymptoticHadwiger.CellSurvival
import AsymptoticHadwiger.LocalRegions

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Local Coin
variable [Fintype V] [DecidableEq V] {d l : ℕ} {δ : ℝ}

structure Trial (G : SimpleGraph V) (d : ℕ) (a b ε : ℝ) where
  Index : Type
  dec : DecidableEq Index
  coins : Finset Index
  support : Index → Finset V
  nonempty : ∀ i ∈ coins, (support i).Nonempty
  p : Index → ℝ
  valid : Valid coins p
  outcome : Finset Index → Finset V
  tiles : ∀ U, Tiling G (outcome U) d a b
  determined : Determined G d coins support (fun U v => v ∈ outcome U)
  survival : ∀ v, 1-ε ≤ @prob Index dec coins p (fun U => v ∈ outcome U)

def Tiling.enlarge (P : Tiling G T d a b) (h : d ≤ l) : Tiling G T l a b where
  cell := P.cell
  mem := P.mem
  sub := P.sub
  same := P.same
  size := P.size
  short x n y m z j := (P.short x n y m z j).mono h
  arc := P.arc
  edges := P.edges
  covers := P.covers
  unique := P.unique
  limit := P.limit

open Mix in
theorem trial (R : Local.Partition G 2 d l δ)
    (w : Rules G d a b δ) (h : δ ≤ 1) {ε : ℝ} (e : 1-ε ≤ (1-δ)^2) :
    Nonempty (Trial G (max l d) a b ε) := by
  letI := R.dec
  exact ⟨⟨Index R.Index V,inferInstance,R.coins.map (left V) ∪ Mix.fresh R.Index V,
    Mix.support R.support,Mix.supported R.nonempty,Mix.chance R.p w,Mix.valid R.valid w,
    selected R.coins R.outcome w,
    fun U => (tiled R.parts w U).some.enlarge (le_max_right _ _),
    determined R.parts R.determined w,
    fun v => e.trans (survival R.valid R.parts w h v (R.survival v))⟩⟩


end
end AHC.Cells

namespace AHC.Schedule
open Finset Filter Real Cells Local
noncomputable section
variable (u : Schedule) (i : Fin u.L)

/-- Lemma 28. The same logarithmic radius bounds the diameter of
every cell and the range of the coins determining survival. -/
theorem cells : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℕ in atTop,
    ∃ r : ℕ, (r:ℝ) ≤ K * log t ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        HadAtMost G t → Bounded G univ ((t:ℝ)^(1+u.β i)) →
        Nonempty (Trial G r ((t:ℝ)^(1+u.η i)) ((t:ℝ)^(1-u.c i/4)) (u.ε/2)) := by
  obtain ⟨K,p,reg⟩ := local_partition (div_pos u.positive (by norm_num : (0:ℝ)<8))
  refine ⟨K,p,?_⟩
  filter_upwards [reg,u.region_law i p,eventually_ge_atTop 1] with t part law ht
  obtain ⟨d,l,hd,hl,R⟩ := part 1 ht
  rw [Nat.cast_one,mul_one] at hd hl
  refine ⟨max l d,by rw [Nat.cast_max]; exact max_le hl hd,?_⟩
  intro V _ _ G minor deg
  obtain ⟨P⟩ := R G minor
  obtain ⟨w⟩ := rules (fun H => law G minor deg H d hd)
  exact trial P w (by linarith only [u.ε_small]) (by nlinarith only [u.positive,sq_nonneg u.ε])

end
end AHC.Schedule
