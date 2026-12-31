import AsymptoticHadwiger.SearchBounds
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}

open Real
variable {ξ loss r g : ℝ} {t i l : ℕ} {D : Finset Names}

namespace SearchBounds
variable (h : SearchBounds t m ξ r g s u)
include h

theorem cost_small (size : P.card ≤ m+1) :
    P.card*s ≤ 1 ∧ (P.card:ℝ)^2*s ≤ 1/2 := by
  have c : (P.card:ℝ) ≤ m+1 := by exact_mod_cast size
  exact ⟨(mul_le_mul_of_nonneg_right c h.ps.le).trans h.size,
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) c 2) h.ps.le).trans h.merge⟩

theorem label_count (hb : b ≤ 13*r/500) (eq : q = (t:ℝ)^(-b))
    (one : ∀ J ∈ E, (J ∩ A).card ≤ 1)
    (cut : ∀ v ∈ I, degree q E {v} ≤ u)
    (permitted : ∀ T ⊆ I, 2 ≤ T.card → degree q E T < price q T * s^(2*T.card))
    (size : I.card ≤ m) : ((listed q s E A I).card:ℝ) ≤ (t:ℝ)^(r/10) := by
  have pq : 0 < q := by rw [eq]; exact rpow_pos_of_pos (zero_lt_one.trans_le h.large) _
  have cap : (I.card:ℝ) ≤ m := Nat.cast_le.mpr size
  have nu := zero_le_one.trans h.pos
  have ns := h.ps.le
  have z := listed_bound pq h.ps nu one cut permitted
    (h.cost_small (size.trans (Nat.le_succ _))).1
  apply le_of_mul_le_mul_right _ (mul_pos pq h.ps)
  refine z.trans (le_trans ?_ (by rw [eq]; exact h.labels b hb : m*u + m^2*s^3 ≤ _))
  gcongr

theorem selected (old : Ledger t ξ q E i l loss) (more : i < t)
    (size : I.card ≤ m)
    (permitted : ∀ T ⊆ I, 2 ≤ T.card → degree q E T < price q T * s^(2*T.card))
    (ok : (a ∈ A ∧ a ∉ listed q s E A I) ∨ (∀ J ∈ E, a ∉ J))
    (sub : P ⊆ insert a I) (mem : a ∈ P)
    (sizes : ∀ J ∈ E, 2 ≤ J.card ∧ J.card ≤ m) :
    Ledger t ξ q (update P a (insert a A) E) (i+1) l loss ∧
    ∀ J ∈ update P a (insert a A) E, 2 ≤ J.card ∧ J.card ≤ m ∧ (J ∩ insert a A).card ≤ 1 := by
  have unlisted (T) (k : T ⊆ I) (n : 1 ≤ T.card) :
      degree q E (insert a T) < q^T.card * s^T.card := by
    rcases ok with ⟨b,v⟩|new
    · exact unlisted_bound v b k n
    exact new_label old.base h.ps new T
  have len := (card_le_card sub).trans ((card_insert_le a I).trans (Nat.add_le_add_right size 1))
  obtain ⟨small,cap⟩ := h.cost_small len
  obtain ⟨bound,new⟩ := selection_update old.base h.ps h.hs permitted unlisted sub mem small
    (cap.trans_lt (by norm_num)) sizes (insert a A)
  exact ⟨old.select more (bound.trans (add_le_add le_rfl cap)),new⟩

theorem decrease (old : Ledger t ξ q E i l loss) (more : ξ*(l+1:ℝ) ≤ 1)
    (size : ∀ T ∈ D, 2 ≤ T.card) (rank : ∀ J ∈ E, J.card ≤ m)
    (fail : ∀ T ∈ D, price q T * s^(2*T.card) ≤ degree q E T) :
    Ledger t ξ (q*s^8) (E + D.val) i (l+1) loss := by
  have v : (m:ℝ)*s^4 ≤ 1 := (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one h.ps.le h.hs (by decide : 4 ≠ 0)) (Nat.cast_nonneg m)).trans
    (by linarith only [h.ps,h.size])
  exact old.failed more h.ps h.fail (failed_tests old.base h.ps h.hs size v rank fail)
end SearchBounds
end
end AHC.Earlier
