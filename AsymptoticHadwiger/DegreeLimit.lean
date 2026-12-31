import AsymptoticHadwiger.BlockMap
import AsymptoticHadwiger.ColourExcess

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {a b c : V}

def bins (t : ℕ) := 2*((budget t+t)/t + 1)
def limit (t : ℕ) := 2*t*(3*bins t)

theorem room (ht : 0 < t) : 2*(budget t+t) < bins t*t := by
  unfold bins
  rw [mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  have low := Nat.mod_lt (budget t+t) ht
  have eq := Nat.mod_add_div (budget t+t) t
  rw [add_mul,one_mul,mul_comm _ t]
  omega

theorem Family.thin [Fintype V] (h : Family G U P) (minor : HadAtMost G t)
    (ht : 0 < t) (nonempty : U.Nonempty) :
    ∃ x ∈ U, (links G P U x).card < limit t := by
  by_contra! many
  let m := bins t
  have pos : 0 < m := by unfold m bins; positivity
  have exists_blocks (x : V) : ∃ L : Fin (2*t) → Finset V, x ∈ U →
      Blocks (links G P U x) L (3*m) := by
    by_cases a : x ∈ U
    · obtain ⟨L,g⟩ := choose_blocks (n:=2*t) (s:=3*m) (many x a)
      exact ⟨L,fun _ => g⟩
    exact ⟨fun _ => ∅,fun e => (a e).elim⟩
  choose L blocks using exists_blocks
  obtain ⟨f,miss⟩ := block_map U L pos (fun x e => (blocks x e).2.1)
  have total := sum_le_sum (s:=univ) (fun j _ => h.colour_bound minor ht L blocks f j)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,← mul_sum,class_sum] at total
  have gap := Nat.mul_lt_mul_of_pos_right (room ht) (card_pos.mpr nonempty)
  change 2*(budget t+t)*U.card < m*t*U.card at gap
  linarith only [total,miss,gap]
end
end AHC.Levels
