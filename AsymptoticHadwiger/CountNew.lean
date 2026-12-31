import AsymptoticHadwiger.ChargeSelection
import AsymptoticHadwiger.SubstituteInfo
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

namespace Designations
variable (s : Designations p d (z^120) δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s


/-- The last step of Lemma 22, in the original weight scale. -/
theorem count_new (space : SamplingSpace p U z)
    (test : TestBounds p (z^120) z) (vld : Extremal p F U d) (room : Room p)
    (hs : δ ≤ 0.01)
    (member : Substitute p d (z^120) L C S (f 0) v)
    (info : SubstituteInfo p d L P S I₀ I₁ I₂ (f 0) i j u v m₀ g)
    (lighter : rounded p d v ≤ rounded p d (f 0))
    (order : rounded p d (f 0) ≤ rounded p d (f n))
    (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z)
    (count : (D.card:ℝ) ≤ z^2) (apart : Separated d.G D)
    (off : ∀ R ∈ D, ∀ x ∈ R, ∀ t ∈ S.erase (f 0), ¬d.G.Adj t x)
    (reg : ∀ R ∈ D, Region d R (z^945))
    (adj : ∀ R ∈ D, z^945 ≤ (hood d.G R v).card)
    (thick : ∀ R ∈ D, ∀ x ∈ R,
      z^945 ≤ ((R.filter fun u => rounded p d u = rounded p d x).card:ℝ))
    (heavy : ∀ R ∈ D, ∃ x ∈ R, δ*rounded p d (f n)/3 ≤ rounded p d x) :
    D.card < ⌈19/δ^2⌉₊ := by
  have many (R) (m : R ∈ D) :
      z^945 ≤ (high (rounded p d) (δ*rounded p d (f n)/3) R).card := by
    obtain ⟨x,r,b⟩ := heavy R m
    refine (thick R m x r).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro t a
    obtain ⟨u,eq⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨u,b.trans_eq eq.symm⟩
  have sub := s.first.trans (erase_subset _ _)
  have is := (erase_subset (f 0) I₀).trans sub
  have n := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    ((card_insert_le v S).trans s.small)).trans few
  have e := space.charge test vld room s.setup.rate s.setup.pos member.1.sample n
    (s.conn.add (sub s.at0) member.2.1) (mem_insert_self _ _) info.full
    (is.trans (subset_insert _ _)) (s.ind0.mono (erase_subset _ _))
    count apart (fun R m x a t h => off R m x a t
      (mem_erase.mpr ⟨(mem_erase.mp h).1,is h⟩)) reg adj many
  have b := s.gains.gain
  unfold excess at b e
  rw [sum_insert member.1.out] at e
  rw [← sum_erase_add _ _ s.at0] at b
  have pos := s.gains.pos.trans_le order
  have hd := s.setup.pos
  have lim : p.L ≤ 2.01 := by linarith only [s.setup.rate,hs]
  have bound : (D.card:ℝ)*δ^2 < 19 := by
    apply lt_of_mul_lt_mul_right _ pos.le
    linarith only [pos,b,e,lighter,order,mul_le_mul_of_nonneg_right lim s.gains.pos.le]
  exact Nat.lt_ceil.mpr ((lt_div_iff₀ (by positivity : 0 < δ^2)).mpr bound)
end Designations
end
end AHC.State.Sample
