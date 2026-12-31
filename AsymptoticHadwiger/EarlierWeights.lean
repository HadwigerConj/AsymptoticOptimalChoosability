import AsymptoticHadwiger.Weighted
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}

/-- Earlier neighbours among real roots. The remaining roots are dummy
roots and have empty neighbourhoods. -/
def earlier (G : SimpleGraph V) (S : Finset V) (v : V) := S.filter (G.Adj v)

def allowance (G : SimpleGraph V) (S : Finset V) (L : ℝ) (t : ℕ) (v : V) : ℝ :=
  1 - (earlier G S v).card / (L*t)

def adjusted (G : SimpleGraph V) (S : Finset V) (L : ℝ) (t : ℕ) (z : V → ℝ) (v : V) :=
  z v / allowance G S L t v

def positive (X : Finset V) (z : V → ℝ) := X.filter fun v => 0 < z v

structure LocalBound (G : SimpleGraph V) (X : Finset V) (E : Multiset (Finset V))
    (m : ℕ) (z : V → ℝ) : Prop where
  pos : 0 < m
  range : ∀ v ∈ X, z v = 0 ∨ 2 / (m:ℝ) < z v ∧ z v ≤ 1
  test : ∀ I ⊆ X, Legal G E I → I.card ≤ m → ∑ v ∈ I, z v ≤ 1

theorem allowance_bounds (ht : 0 < t) (hL : 2 ≤ L) (size : S.card ≤ t) (v : V) :
    1/2 ≤ allowance G S L t v ∧ allowance G S L t v ≤ 1 := by
  have dh : ((earlier G S v).card:ℝ) ≤ t :=
    Nat.cast_le.mpr ((card_filter_le _ _).trans size)
  have a : 0 < L := by linarith
  have p : 0 < L*t := by positivity
  unfold allowance
  have b : (earlier G S v).card / (L*t) ≤ (1:ℝ)/2 := by
    apply (div_le_iff₀ p).mpr
    linarith only [dh,mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) t)]
  exact ⟨by linarith,sub_le_self _ (by positivity)⟩

theorem adjusted_bounds (ht : 0 < t) (hL : 2 ≤ L) (size : S.card ≤ t) (nz : 0 ≤ z v) :
    z v ≤ adjusted G S L t z v ∧ adjusted G S L t z v ≤ 2*z v := by
  obtain ⟨l,u⟩ := allowance_bounds (G:=G) ht hL size v
  have pos : 0 < allowance G S L t v := by linarith
  refine ⟨(le_div_iff₀ pos).mpr (mul_le_of_le_one_right nz u),(div_le_iff₀ pos).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left l nz]

namespace LocalBound
variable (a : LocalBound G X E m z)
include a

theorem support (sub : I ⊆ positive X z) (legal : Legal G E I) :
    I.card < m ∧ ∑ v ∈ I, z v ≤ 1 := by
  have ix := sub.trans (show positive X z ⊆ X from filter_subset _ _)
  suffices I.card < m from ⟨this,a.test I ix legal this.le⟩
  by_contra! many
  obtain ⟨J,s,c⟩ := exists_subset_card_eq many
  have l : Legal G E J :=
    ⟨legal.1.mono s,fun K e k => legal.2 K e (k.trans s)⟩
  have upper := a.test J (s.trans ix) l c.le
  have low : ∑ _v ∈ J, (2:ℝ)/m ≤ ∑ v ∈ J, z v := by
    refine sum_le_sum ?_
    intro v h
    have p := (mem_filter.mp (sub (s h))).2
    exact ((a.range v (ix (s h))).resolve_left p.ne').1.le
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
  rw [sum_const,nsmul_eq_mul,c,mul_div_cancel₀ _ hm] at low
  linarith

theorem adjusted_sum (ht : 0 < t) (hL : 2 ≤ L) (size : S.card ≤ t)
    (sub : I ⊆ positive X z) (legal : Legal G E I) :
    ∑ v ∈ I, adjusted G S L t z v ≤ 2 := by
  calc
    _ ≤ ∑ v ∈ I, 2*z v := sum_le_sum fun v h =>
      (adjusted_bounds (G:=G) ht hL size (mem_filter.mp (sub h)).2.le).2
    _ ≤ 2 := by rw [← mul_sum]; linarith only [(a.support sub legal).2]
end LocalBound
end
end AHC.Earlier
