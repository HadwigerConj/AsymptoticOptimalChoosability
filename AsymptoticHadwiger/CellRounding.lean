import AsymptoticHadwiger.CellGrowth
import AsymptoticHadwiger.CellMinor

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Real
variable {N : ℕ}

theorem round_sizes (big : 1024 ≤ z) (high : z^11 ≤ p)
    (large : p*z^102 ≤ 2*(N:ℝ)) (cap : log N < z/64) :
    ∃ d : Sizes, d.p = p ∧ d.D = p*z^3 ∧ Bounds d N ∧ d.q = p*z^3 := by
  have one : 1 ≤ z := by linarith only [big]
  have zp := zero_lt_one.trans_le one
  have up {i : ℕ} (m : 1 ≤ i) : 1024 ≤ z^i :=
    big.trans (by simpa using pow_le_pow_right₀ one m)
  have pbig := (up (by decide : 1 ≤ 11)).trans high
  have p1 : 1 ≤ p := by linarith only [pbig]
  have pos := zero_lt_one.trans_le p1
  have nlarge : 2 ≤ N := by
    have b := le_mul_of_one_le_right pos.le (one_le_pow₀ (n := 102) one)
    have c : 2 ≤ (N:ℝ) := by linarith only [large,pbig,b]
    exact_mod_cast c
  let s := ⌈z^32⌉₊
  have sl : z^32 ≤ (s:ℝ) := Nat.le_ceil _
  have su : (s:ℝ) ≤ 2*z^32 := by
    have l : (s:ℝ) < z^32+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [l,up (by decide : 1 ≤ 32)]
  have sp := (pow_pos zp 32).trans_le sl
  obtain ⟨room,lt⟩ := order_room big p1 large su sp
  let d : Sizes := ⟨p,p*z^3,s,⌊z^4/4⌋₊,⌊(N:ℝ)/(s*z^16)⌋₊,⌊p*s/8⌋₊,⌊p/z^10⌋₊,p*z^3⟩
  refine ⟨d,rfl,rfl,Rounded.bounds (z := z) ?_,rfl⟩
  refine ⟨big,pos,rfl,rfl,nlarge,cap,?_,?_,sl,?_,?_,lt,?_,?_,?_,?_⟩
  · have l : 2 ≤ z^4/4 := by linarith only [up (by decide : 1 ≤ 4)]
    change z^4 ≤ 8*(⌊z^4/4⌋₊:ℝ)
    linarith only [half_floor l]
  · have u := Nat.floor_le (by positivity : 0 ≤ z^4/4)
    change 2*(⌊z^4/4⌋₊:ℝ)+1 ≤ z^4
    linarith only [u,up (by decide : 1 ≤ 4)]
  · have u := Nat.floor_le (by positivity : 0 ≤ (N:ℝ)/(s*z^16))
    rw [mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp u
  · have u := (div_le_iff₀ (by positivity)).mp (half_floor room)
    rw [mul_assoc (2*(d.L:ℝ))]
    exact u
  · have u := Nat.floor_le (by positivity : 0 ≤ p*s/8)
    change 8*(⌊p*s/8⌋₊:ℝ) ≤ p*s
    linarith only [u]
  · have u : 2 ≤ p*s/8 := by
      have l := le_mul_of_one_le_right pos.le ((one_le_pow₀ one).trans sl)
      linarith only [l,pbig]
    change p*s ≤ 16*(⌊p*s/8⌋₊:ℝ)
    linarith only [half_floor u]
  · exact (le_div_iff₀ (by positivity : 0 < z^10)).mp (Nat.floor_le (by positivity))
  · have u : 2 ≤ p/z^10 := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ z*z^10 := mul_le_mul_of_nonneg_right (by linarith only [big]) (by positivity)
        _ = z^11 := by ring
        _ ≤ _ := high
    exact (div_le_iff₀ (by positivity)).mp (half_floor u)

end
end AHC.Cells
