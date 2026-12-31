import AsymptoticHadwiger.Basic

namespace AHC.Cells
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Real
variable {w : V → ℝ} {q : ℝ} {J : ℕ} {i j k : ℤ}

def group (q u : ℝ) : ℤ := ⌊log u/log q⌋

theorem group_gap (h : 1 < q) (p : 0 < a) (l : 0 < b)
    (e : group q a + 2 ≤ group q b) : q*a ≤ b := by
  have u := log_pos h
  have q0 := zero_lt_one.trans h
  have eq : (group q a:ℝ) + 2 ≤ (group q b:ℝ) := by exact_mod_cast e
  have hi := (le_div_iff₀ u).mp (eq.trans (Int.floor_le (log b/log q)))
  have t := (div_lt_iff₀ u).mp (Int.lt_floor_add_one (log a/log q))
  apply (log_le_log_iff (by positivity) l).mp
  rw [log_mul q0.ne' p.ne']
  unfold group at hi
  linarith only [hi,t]

theorem group_ratio (h : 1 < q) (p : 0 < a) (l : 0 < b)
    (e : group q a + 1 ≤ group q b + J) : a ≤ q^J*b := by
  have u := log_pos h
  have q0 := zero_lt_one.trans h
  have hi := (le_div_iff₀ u).mp (Int.floor_le (log b/log q))
  have t := (div_lt_iff₀ u).mp (Int.lt_floor_add_one (log a/log q))
  have eq : (group q a:ℝ) + 1 ≤ (group q b:ℝ) + J := by exact_mod_cast e
  apply (log_le_log_iff p (by positivity)).mp
  rw [log_mul (by positivity) l.ne',log_pow]
  unfold group at eq
  linarith only [hi,t,mul_le_mul_of_nonneg_right eq u.le]

def blockIndex (J : ℕ) (i k : ℤ) := (i-k)/J

theorem same_block (p : 0 < J) (h : blockIndex J i k = blockIndex J j k) :
    i+1 ≤ j+J := by
  have l : 0 < (J:ℤ) := by exact_mod_cast p
  unfold blockIndex at h
  have a := Int.emod_add_mul_ediv (i-k) J
  have c := Int.emod_add_mul_ediv (j-k) J
  have u := Int.emod_lt_of_pos (i-k) l
  have v := Int.emod_nonneg (j-k) l.ne'
  rw [h] at a
  omega

theorem different_blocks (p : 0 < J) (lo : 0 ≤ k) (hi : k < J)
    (a : j % J ≠ k) (h : blockIndex J i k < blockIndex J j k) : i+2 ≤ j := by
  have l : 0 < (J:ℤ) := by exact_mod_cast p
  unfold blockIndex at h
  have b := Int.emod_add_mul_ediv (i-k) J
  have c := Int.emod_add_mul_ediv (j-k) J
  have u := Int.emod_lt_of_pos (i-k) l
  have v : 0 < (j-k) % J := by
    have nn := Int.emod_nonneg (j-k) l.ne'
    by_contra! z
    have eq : j = k + J*((j-k)/J) := by omega
    apply a
    conv => lhs; arg 1; rw [eq]
    rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt lo hi]
  have m := mul_le_mul_of_nonneg_left (show (i-k)/J+1 ≤ (j-k)/J by omega) l.le
  rw [mul_add,mul_one] at m
  omega

end
end AHC.Cells
