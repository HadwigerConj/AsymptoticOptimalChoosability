import AsymptoticHadwiger.HeavyAddition
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}

variable {J' : Set ℕ} {δ : ℝ} {w : ℕ → ℝ}
variable {H Y : Names} {cost : ℝ}

variable {j u : ℕ}

variable {N K M' : Names} {o : ℝ}

variable {H₀ l₀ m₀ ω : ℝ} {I₀ I₁ I₂ : Names}


theorem SamplingSpace.charge (space : SamplingSpace p U z)
    (test : TestBounds p (z^120) z) (vld : Extremal p F U d) (room : Room p)
    (rate : p.L-1 = 1+δ) (pos : 0 < δ)
    (initial : Sampled d p.q (z^120) B) (few : (2:ℝ)^B.card ≤ z)
    (conn : Joined d.G B) (atV : v ∈ B)
    (full : ∀ l ∈ d.A, ∃ t ∈ B, d.G.Adj t l)
    (sub : I ⊆ B) (ind : d.G.IsIndepSet ↑I)
    (count : (D.card:ℝ) ≤ z^2) (apart : Separated d.G D)
    (off : ∀ R ∈ D, ∀ x ∈ R, ∀ t ∈ I, ¬d.G.Adj t x)
    (reg : ∀ W ∈ D, Region d W (z^945))
    (adj : ∀ W ∈ D, z^945 ≤ (hood d.G W v).card)
    (many : ∀ W ∈ D, z^945 ≤ (high (rounded p d) h W).card) :
    excess p d B I + D.card * δ * h / 2 < 0 := by
  have nz : 1 ≤ z := by linarith only [space.large]
  have loss : z^940 + ((∅ : Names).card:ℝ) ≤ z^945 := by
    simp only [card_empty,Nat.cast_zero,add_zero]
    exact pow_le_pow_right₀ nz (by decide)
  have joint : Joint d p.q (z^120) D (fun W => W \ ∅)
      (goalsAt d.G v (rounded p d) h ∅) B (4*z^80) := by
    apply sample_many space.large vld space.nonneg space.rho space.rank space.order initial few count
    · exact fun W m => (reg W m).delete (by positivity) loss
    · intro W m R e
      simp only [goalsAt,sdiff_empty,mem_insert,mem_singleton] at e
      rw [sdiff_empty]
      rw [card_empty,Nat.cast_zero,add_zero] at loss
      rcases e with rfl|rfl
      · exact ⟨filter_subset _ _,loss.trans (adj W m)⟩
      exact ⟨filter_subset _ _,loss.trans (many W m)⟩
    intro W _
    have b : (goalsAt d.G v (rounded p d) h ∅ W).card ≤ 2 := by
      unfold goalsAt
      exact (card_insert_le _ _).trans (by simp)
    exact (Nat.cast_le.mpr b).trans (by
      norm_num
      linarith only [space.large,power_large space.large (by decide : 0 < 2000)])
  obtain ⟨T,s,dis,meets⟩ := joint
  choose! A inside hits _ using meets
  have subset (W) (m : W ∈ D) : A W ⊆ W := (hits W m).sub.trans sdiff_subset
  have inj : Set.InjOn A ↑D := by
    intro W m Q n e
    by_contra ne
    obtain ⟨x,u,_⟩ := (hits W m).at_high.1
    exact (apart W m Q n ne x (subset W m u) x (subset Q n (e ▸ u))).1 rfl
  rw [← card_image_of_injOn inj]
  apply test.charge_pieces vld room rate pos s dis conn atV full sub ind
  · intro R m
    obtain ⟨W,a,rfl⟩ := mem_image.mp m
    exact ⟨inside W a,(hits W a).joined,(hits W a).at_high⟩
  · intro R m K n ne x a u b
    obtain ⟨W,r,rfl⟩ := mem_image.mp m
    obtain ⟨Q,l,rfl⟩ := mem_image.mp n
    exact apart W r Q l (fun e => ne (congrArg A e)) x (subset W r a) u (subset Q l b)
  intro R m x a
  obtain ⟨W,r,rfl⟩ := mem_image.mp m
  exact off W r x (subset W r a)
end
end AHC.State.Sample
