import AsymptoticHadwiger.WindowGraphs
import AsymptoticHadwiger.Prepared

namespace AHC.Schedule
open Finset Levels Local Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {V : Type} [Fintype V] [DecidableEq V]
  {G F J : SimpleGraph V} {l : V → ℕ} {D t q d : ℕ} {x v : V} {X Y S H : Finset V}
  {K : ℝ}

open Cells
variable {L : ℝ} {j : Fin t} {r : ℕ}


abbrev Partitions (G : SimpleGraph V) (l : V → ℕ) (q t d : ℕ) :=
  Prepared (u.ambient i G l q) d ((t:ℝ)^(1+u.η i)) ((t:ℝ)^(1-u.c i/4)) u.ε t

theorem finite_bound {ι : Type} [Fintype ι] [Nonempty ι] {B : ι → ℝ}
    (h : ∀ i, 0 < B i) : ∃ K : ℝ, 0 < K ∧ ∀ i, B i ≤ K := by
  obtain ⟨i,_,a⟩ := exists_max_image univ B univ_nonempty
  exact ⟨B i,h i,fun j => a j (mem_univ _)⟩

theorem all_windows : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℕ in atTop,
    ∃ d : ℕ, 1 ≤ d ∧ (d:ℝ) ≤ K*log t ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {l : V → ℕ}
        {D : ℕ}, HadAtMost G t → Levelled (u.scales D) G l t →
        ∀ (i : Fin u.L) (q : ℕ), Nonempty (u.Partitions i G l q t d) := by
  letI : Nonempty (Fin u.L) := ⟨u.first⟩
  choose B p h using u.prepared
  obtain ⟨K,k,b⟩ := finite_bound p
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [Records.log_times.eventually_ge_atTop 1,
    Filter.eventually_all.mpr h] with t big a
  change 1 ≤ log (t:ℝ) at big
  have pos := zero_lt_one.trans_le big
  let d := ⌈K*log t⌉₊
  refine ⟨d,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · unfold d
    linarith only [big,Nat.ceil_lt_add_one (by positivity : 0 ≤ K*log t)]
  intro V _ _ G l D minor level i q
  obtain ⟨r,rad,ready⟩ := a i
  obtain ⟨P⟩ := ready (u.ambient i G l q) (weaker (u.ambient_sub i) minor)
    (u.ambient_degree i level q)
  have le : r ≤ d := by
    have t := (rad.trans (mul_le_mul_of_nonneg_right (b i) pos.le)).trans (Nat.le_ceil _)
    exact_mod_cast t
  exact ⟨⟨P.vertices,fun j => (P.tiles j).enlarge le,P.failures⟩⟩

omit [DecidableEq V] [Fintype V] in
theorem close_mono {y : V} (a : F ≤ G) (c : Close F r x y) : Close G r x y := by
  obtain ⟨n,b,z⟩ := c.steps (U := Set.univ) (fun _ _ => Set.mem_univ _)
  have lift {v w : V} {m : ℕ} (p : Steps F Set.univ m v w) : Steps G Set.univ m v w := by
    induction p with
    | nil => exact .nil
    | cons h e _ ih => exact .cons h (a e) ih
  exact (lift z).close.mono b

end
end AHC.Schedule
