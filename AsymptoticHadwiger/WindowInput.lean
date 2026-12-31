import AsymptoticHadwiger.WindowLookup
import AsymptoticHadwiger.InitialLists
import AsymptoticHadwiger.ColourPartitions

namespace AHC.Schedule
open Finset Levels Local Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {V : Type} [Fintype V] [DecidableEq V]
  {G F J : SimpleGraph V} {l : V → ℕ} {D t q d : ℕ} {x v : V} {X Y S H : Finset V}
  {K : ℝ}

open Cells
variable {L : ℝ} {j : Fin t} {r : ℕ}

/-- Parameters fixed before the graph and t are chosen. -/
structure Timing where
  ω : ℝ
  M : ℕ
  pos : 0 < ω
  tiny : ω ≤ 1
  close : ∀ i, ω < u.τ*u.φ i/10^4
  long : u.maxB+10 < M
  mix : u.Mixed M ω

theorem timing : Nonempty u.Timing := by
  obtain ⟨i,_,b⟩ := exists_min_image univ u.φ ⟨u.first,mem_univ _⟩
  have z := u.φ_pos i
  have xp := u.pos
  have a : 0 < u.τ := by unfold τ; positivity
  let ω := min 1 (u.τ*u.φ i/20000)
  have p : 0 < ω := by unfold ω; positivity
  obtain ⟨M,h,k⟩ := u.mixing p
  refine ⟨⟨ω,M,p,min_le_left _ _,?_,h,k⟩⟩
  intro j
  have t := mul_le_mul_of_nonneg_left (b j (mem_univ _)) a.le
  have small : ω ≤ u.τ*u.φ i/20000 := min_le_right _ _
  linarith only [small,t,mul_pos a z]

variable {u} (A : u.Timing)

def Timing.width := 2*A.M+4*u.maxB+10

theorem Timing.wide : u.maxB + A.M ≤ A.width := by unfold width; omega

def Timing.exponent := 3+u.b*((2*A.width+1:ℕ):ℝ)

theorem Timing.exponent_pos : 0 < A.exponent := by
  have := u.b_pos
  unfold exponent
  positivity

/-- All the choices made before the first activation step. -/
structure Timing.Input {C : Type} (G : SimpleGraph V) (lists : V → Finset C)
    (L : ℝ) (t : ℕ) (B : ℝ) where
  size : ∀ x, (lists x).card = u.listSize L t
  big : 1 ≤ t
  level : V → ℕ
  valid : Levelled (u.scales A.width) G level t
  radius : ℕ
  positive : 1 ≤ radius
  cells : u.Table G level t radius L
  slot : V → u.Slot
  assigned : u.Satisfies (cells.checks big) G level A.M A.ω slot
  diam : ℕ
  parts : C → Parts (nearby G level A.width) diam
  good : GoodParts (nearby G level A.width) lists (radius+2) diam t A.ω parts
  bound : ∀ j x, (((parts j).part x).card:ℝ) ≤ exp (B*(log t)^3)

variable (u)

def Source (L : ℝ) (P : ∀ {V : Type}, SimpleGraph V → Prop) :=
  ∀ K : ℝ, 0 < K → ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {l : V → ℕ} {D d : ℕ}, HadAtMost G t → P G →
      Levelled (u.scales D) G l t → (d:ℝ) ≤ K*log t → u.Supply G l t d L

theorem transfer_source {a : ℝ} (transfer : TransferInput L a)
    (low : 2 ≤ L) (high : L ≤ 11/5) (int : ∃ N : ℕ, u.ξ*N = 1)
    (gap : u.ξ/10000000000 < a) : u.Source L (fun _ => True) := by
  intro K k
  filter_upwards [u.supplied k transfer low high int gap] with t f
  exact fun m _ level rad => f m level rad

theorem clique_source {s : ℕ} (hs : 3 ≤ s) (gap : u.ξ/10000000000 < 1/(2*(s:ℝ)-3)) :
    u.Source 1 (fun G => G.CliqueFree s) := by
  intro _ _
  filter_upwards [u.clique_supply hs gap] with t f
  exact fun _ free level _ => f level free

end
end AHC.Schedule
