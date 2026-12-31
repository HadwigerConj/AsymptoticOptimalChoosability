import AsymptoticHadwiger.WindowInput

namespace AHC.Schedule
open Finset Levels Local Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {V : Type} [Fintype V] [DecidableEq V]
  {G F J : SimpleGraph V} {l : V → ℕ} {D t q d : ℕ} {x v : V} {X Y S H : Finset V}
  {K : ℝ}

open Cells
variable {L : ℝ} {j : Fin t} {r : ℕ}

variable {u} (A : u.Timing) {P : ∀ {V : Type}, SimpleGraph V → Prop}

/-- All the deterministic data for the activation argument. The
threshold depends on the parameters, uniformly over the graph,
palette, and lists. -/
theorem Timing.prepare (sp : u.Spaced) (low : 1 ≤ L) (high : L ≤ 11/5)
    (source : u.Source L P) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ {V C : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), HadAtMost G t → P G → ∀ lists : V → Finset C,
        (∀ x, (lists x).card = u.listSize L t) → Nonempty (A.Input G lists L t B) := by
  obtain ⟨K,k,windows⟩ := u.all_windows
  have b := A.exponent_pos
  have p : 0 < K+2 := by positivity
  obtain ⟨B,h,parts⟩ := colour_partitions p b A.pos
  refine ⟨B*(1+A.exponent),by positivity,?_⟩
  filter_upwards [windows,parts,source K k,u.levels A.width,
    u.assignment k b sp A.pos A.tiny A.mix,Records.log_times.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with t win part tests lev asgn large ht
  intro V C _ _ G minor cond lists cards
  obtain ⟨d,dp,small,regions⟩ := win
  obtain ⟨l,valid⟩ := lev G minor
  obtain ⟨T⟩ := u.table (regions minor valid) (tests minor cond valid small)
  let F := nearby G l A.width
  have bound : Bounded F univ ((t:ℝ)^A.exponent) := u.nearby_degree valid
  have tp : 1 ≤ t := by omega
  obtain ⟨z,ok⟩ := asgn G F l valid bound small (T.checks tp) (T.nearby_checks tp dp A.wide)
  have pad : ((d+2:ℕ):ℝ) ≤ (K+2)*log t := by
    change 1 ≤ log (t:ℝ) at large
    push_cast
    linarith only [large,small]
  obtain ⟨r,diam,law⟩ := part _ pad
  obtain ⟨a,c⟩ := u.list_bounds low high t
  have weak : HadAtMost F t := weaker (fun _ _ e => e.1) minor
  obtain ⟨P,good⟩ := law F weak bound _ a (by omega) lists cards
  exact ⟨⟨cards,tp,l,valid,d,dp,T,z,ok,r,P,good,
    fun j x => parts_size b (by exact_mod_cast ht) diam bound (P j) x⟩⟩

end
end AHC.Schedule
