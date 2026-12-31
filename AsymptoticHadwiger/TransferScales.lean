import AsymptoticHadwiger.Levels

namespace AHC

/-- The parameters used for the transfer. The separation of scales
needed later in the scheduling argument is not needed for Lemma 26. -/
structure Schedule where
  ξ : ℝ
  R : ℕ
  pos : 0 < ξ
  small : ξ < 1/10^8
  growth : 0 < R

namespace Schedule
open Filter Real
noncomputable section
variable (p : Schedule)

def ε := p.ξ/100
def τ := p.ξ^50
def L := ⌈10/(p.ε*p.τ)⌉₊
def J := ⌈100/p.ε⌉₊
def K₀ := ⌈1/p.ξ⌉₊

theorem positive : 0 < p.ε := div_pos p.pos (by norm_num)
theorem length_pos : 0 < p.L := by
  have := p.positive
  have := p.pos
  unfold L τ
  exact Nat.ceil_pos.mpr (by positivity)

theorem width_pos : 0 < p.J := by
  have := p.positive
  exact Nat.ceil_pos.mpr (by positivity)

theorem rank : 2 ≤ p.K₀ := by
  have z : (2:ℝ) ≤ 1/p.ξ := (le_div_iff₀ p.pos).mpr (by linarith only [p.small])
  exact_mod_cast z.trans (Nat.le_ceil _)

/-- The paper's scale i+1 is represented by i in Fin L. -/
def B (i : Fin p.L) := p.J*p.R^i.val
def r (i : Fin p.L) := (p.R:ℝ)^i.val / (p.R:ℝ)^(p.L-1)
def η (i : Fin p.L) := 1/10^10*p.ξ*p.r i
def α (i : Fin p.L) := p.η i/100
def c (i : Fin p.L) := p.α i/(10*p.J)
def β (i : Fin p.L) := p.c i/1000
def first : Fin p.L := ⟨0,p.length_pos⟩
def b := p.β p.first/(100*p.B p.first)
def H (i : Fin p.L) := 2+⌈p.r i/p.b⌉₊

theorem B_pos (i : Fin p.L) : 0 < p.B i :=
  Nat.mul_pos p.width_pos (pow_pos p.growth _)

theorem r_pos (i : Fin p.L) : 0 < p.r i := by
  have := p.growth
  unfold r
  positivity

theorem r_le (i : Fin p.L) : p.r i ≤ 1 := by
  have one : 1 ≤ (p.R:ℝ) := by exact_mod_cast p.growth
  unfold r
  apply div_le_one_of_le₀ _ (by positivity)
  exact pow_le_pow_right₀ one (by omega)

theorem β_pos (i : Fin p.L) : 0 < p.β i := by
  have := p.r_pos i
  have := p.pos
  have := p.width_pos
  unfold β c α η
  positivity

theorem b_pos : 0 < p.b := by
  have := p.β_pos p.first
  have := p.B_pos p.first
  unfold b
  positivity

theorem balance (i : Fin p.L) : p.b*p.B i = p.β i/100 := by
  have j : 0 < (p.J:ℝ) := by exact_mod_cast p.width_pos
  have r0 : 0 < (p.R:ℝ) := by exact_mod_cast p.growth
  unfold b β c α η r B first
  simp only [pow_zero,Nat.cast_mul,Nat.cast_pow,mul_one]
  field_simp

theorem gap (i : Fin p.L) : p.b*((4*p.B i+4:ℕ):ℝ) < p.β i := by
  have one : 1 ≤ (p.B i:ℝ) := by exact_mod_cast p.B_pos i
  have le := le_mul_of_one_le_right p.b_pos.le one
  push_cast
  linarith only [p.balance i,p.β_pos i,le]

theorem separation (i : Fin p.L) : p.r i < p.b*((p.H i-1:ℕ):ℝ) := by
  have z := (div_le_iff₀ p.b_pos).mp (Nat.le_ceil (p.r i/p.b))
  rw [H,show 2+⌈p.r i/p.b⌉₊-1 = 1+⌈p.r i/p.b⌉₊ by omega]
  push_cast
  linarith only [z,p.b_pos]

def scales (D : ℕ) : Levels.Scales (Fin p.L) where
  b := p.b
  ξ := p.ξ
  k := p.K₀
  D := D
  w i := 4*p.B i+4
  h i := p.H i-1
  β := p.β
  γ i := p.r i/5
  pos := p.b_pos
  small := p.pos
  cap := by linarith only [p.small]
  rank := p.rank
  low i := div_pos (p.r_pos i) (by norm_num)
  high i := by linarith only [p.r_le i]
  degree := p.gap
  records i := by linarith only [p.r_pos i,p.separation i]

/-- Lemma 26 with the transfer parameters. D may be any natural number. -/
theorem levels (D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [Fintype V] (G : SimpleGraph V), HadAtMost G t →
      ∃ l, Levels.Levelled (p.scales D) G l t :=
  Levels.levels (p.scales D)

end
end Schedule
end AHC
