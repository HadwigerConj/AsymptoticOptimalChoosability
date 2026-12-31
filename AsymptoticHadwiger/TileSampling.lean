import AsymptoticHadwiger.CoinTrim
import AsymptoticHadwiger.CellTiling
import AsymptoticHadwiger.Distribution

namespace AHC.Cells.Tiling
open Finset Coin Real
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  {T H S U W : Finset V} {d m : ℕ} {a b c θ ξ N : ℝ} {r : V → ℝ}
  (P : Tiling F T d a b) {x y : V}

/-- Only cells containing a vertex eligible for the colour require a draw. -/
def Targets (S : Finset V) (H : Finset V) :=
  (S ∩ T).filter (fun x => P.cell x = H)

omit [Fintype V] in
theorem targets_cell (h : x ∈ T) (S : Finset V) :
    P.Targets S (P.cell x) = S ∩ P.cell x := by
  ext y
  simp only [Targets,mem_filter,mem_inter]
  constructor
  · rintro ⟨⟨s,t⟩,e⟩
    exact ⟨s,e ▸ P.mem _ t⟩
  rintro ⟨s,t⟩
  exact ⟨⟨s,P.sub x h t⟩,(P.same x h y t).symm⟩

abbrev Bits (V : Type) := Finset V × Finset V

/-- A draw for each cell with the prescribed marginals. -/
structure Sampling (G : SimpleGraph V) (S : Finset V) (m : ℕ) (r : V → ℝ) where
  law : Finset V → Finset V → ℝ
  draw : Draw law (fun H I => I ⊆ P.Targets S H ∧ G.IsIndepSet ↑I ∧ I.card ≤ m)
  mass : ∀ H v, marginal (law H) v = if v ∈ P.Targets S H then r v else 0

theorem sampling (dist : ∀ x ∈ S ∩ T, Distribution G m (S ∩ P.cell x) r) :
    Nonempty (P.Sampling G S m r) := by
  have d (H : Finset V) : Distribution G m (P.Targets S H) r := by
    by_cases l : (P.Targets S H).Nonempty
    · obtain ⟨x,h⟩ := l
      obtain ⟨a,rfl⟩ := mem_filter.mp h
      rw [P.targets_cell (mem_inter.mp a).2]
      exact dist x a
    rw [not_nonempty_iff_eq_empty.mp l]
    exact ⟨atom ∅ 1,atom_valid (by simp [SimpleGraph.IsIndepSet]) (by simp) zero_le_one,
      atom_total,by simp⟩
  choose μ v e g using d
  obtain ⟨A⟩ := Coin.draw (fun H => (v H).nonneg) e (fun H => (v H).valid)
  exact ⟨⟨μ,A,g⟩⟩

variable {P} (R : P.Sampling G S m r)

namespace Sampling

def raw (A : Finset (Bits V)) :=
  (S ∩ T).filter (fun x => x ∈ R.draw.pick (P.cell x) A)

theorem raw_mem (A : Finset (Bits V)) :
    x ∈ R.raw A ↔ x ∈ S ∩ T ∧ x ∈ R.draw.pick (P.cell x) A := mem_filter

theorem in_cell (A : Finset (Bits V)) (h : x ∈ T) :
    P.cell x ∩ R.raw A ⊆ R.draw.pick (P.cell x) A := by
  intro y n
  obtain ⟨m,k⟩ := mem_inter.mp n
  rw [P.same x h y m]
  exact ((R.raw_mem A).mp k).2

theorem raw_prob (v : V) : chance univ R.draw.law R.raw v =
    if v ∈ S ∩ T then r v else 0 := by
  by_cases l : v ∈ S ∩ T
  · unfold chance prob
    simp only [raw_mem,l,true_and,if_true]
    rw [R.draw.expected (P.cell v) (fun I => flag (v ∈ I))]
    have e := R.mass (P.cell v) v
    rw [if_pos (show v ∈ P.Targets S (P.cell v) from mem_filter.mpr ⟨l,rfl⟩)] at e
    simpa [flag,marginal] using e
  simp [chance,prob,raw_mem,l,flag]

theorem read (x : V) :
    Reads univ (Coin.group (Finset V) (P.cell x)) (fun A => x ∈ R.raw A) := by
  intro A B a b e
  simp only [raw_mem,R.draw.reads (P.cell x) A B a b e]

end Sampling
end
end AHC.Cells.Tiling
