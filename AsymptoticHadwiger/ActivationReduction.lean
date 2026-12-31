import AsymptoticHadwiger.ActivationParameters
import AsymptoticHadwiger.ActivationOrder
import AsymptoticHadwiger.Statements

namespace AHC.Schedule
open Finset Coin Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n j : ℕ} {a B : ℝ}

variable {u} (A : u.Timing) {L δ : ℝ} {P : ∀ {V : Type}, SimpleGraph V → Prop}

/-- The common rounding task for Theorems 2 and 4. -/
def Timing.Rounding (L : ℝ) :=
  ∀ B : ℝ, 0 < B → ∀ᶠ t : ℕ in atTop, ∀ {V C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {G : SimpleGraph V} {lists : V → Finset C},
    HadAtMost G t → ∀ T : A.Input G lists L t B, T.Rounds

theorem Timing.list_bound (sp : u.Spaced) (lo : 1 ≤ L) (hi : L ≤ 11/5)
    (gap : 1000*u.ξ < δ) (source : u.Source L P) (rounding : A.Rounding L) :
    ∀ᶠ t : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      HadAtMost G t → P G → (listChromatic G : ℝ) ≤ (L+δ)*t := by
  obtain ⟨K,k,prep⟩ := A.prepare sp lo hi source
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [prep,rounding K k,A.afford k,lim.eventually_ge_atTop (1/u.ε)]
    with t prepare rounds price large
  intro V _ G minor cond
  have big : 1 ≤ u.ε*t := (div_le_iff₀' u.positive).mp large
  have h : Choosable G (u.listSize L t) := by
    apply finite_lists
    intro C _ _ lists size
    obtain ⟨T⟩ := prepare G minor cond lists size
    exact T.colour lo hi k price big (rounds minor T)
  have z : 0 ≤ L+1000*u.ξ := by linarith only [lo,u.pos]
  have b : (u.listSize L t:ℝ) ≤ (L+1000*u.ξ)*t :=
    Nat.floor_le (mul_nonneg z (Nat.cast_nonneg _))
  exact (Nat.cast_le.mpr (listChromatic_le_iff.mpr h)).trans
    (b.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl gap.le) (Nat.cast_nonneg _)))

theorem transfer_of_rounding (rounds : ∀ {u : Schedule} (A : u.Timing)
    {L : ℝ}, 2 ≤ L → L ≤ 11/5 → A.Rounding L) : Goals.transfer := by
  intro L a low hi ha transfer δ pos
  obtain ⟨u,h,int,gap,small⟩ := parameters pos ha
  obtain ⟨A⟩ := u.timing
  have source := u.transfer_source transfer low hi int small
  filter_upwards [A.list_bound h (by linarith only [low]) hi gap source
    (rounds A low hi)] with t bound
  exact fun V _ G minor => bound V G minor trivial

theorem clique_of_rounding (rounds : ∀ {u : Schedule} (A : u.Timing), A.Rounding 1) :
    Goals.boundedClique := by
  intro s hs δ pos
  have p : 0 < 1/(2*(s:ℝ)-3) := by
    have r : 3 ≤ (s:ℝ) := by exact_mod_cast hs
    exact one_div_pos.mpr (by linarith only [r])
  obtain ⟨u,h,_,gap,small⟩ := parameters pos p
  obtain ⟨A⟩ := u.timing
  exact A.list_bound h le_rfl (by norm_num) gap (u.clique_source hs small) (rounds A)

end
end AHC.Schedule
