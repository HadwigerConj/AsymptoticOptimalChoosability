import AsymptoticHadwiger.MinorDegrees

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

def cross (G : SimpleGraph V) (X Y : Finset V) : ℝ := ∑ x ∈ X, (degreeIn G Y x : ℝ)

def Bounded (G : SimpleGraph V) (H : Finset V) (D : ℝ) :=
  ∀ x ∈ H, (degreeIn G H x : ℝ) ≤ D

theorem cross_swap (G : SimpleGraph V) (X Y : Finset V) : cross G X Y = cross G Y X := by
  have h := Records.double X Y G.Adj
  have eq (y : V) : (fun x => G.Adj x y) = G.Adj y := funext fun _ => propext (G.adj_comm _ _)
  simp only [eq] at h
  exact h

theorem cross_mono (G : SimpleGraph V) (X : Finset V) (s : Y ⊆ W) :
    cross G X Y ≤ cross G X W :=
  sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card (filter_subset_filter _ s))

theorem Bounded.sub (h : Bounded G H D) (s : U ⊆ H) : Bounded G U D := by
  intro x m
  have l : degreeIn G U x ≤ degreeIn G H x := card_le_card (filter_subset_filter _ s)
  exact (Nat.cast_le.mpr l).trans (h _ (s m))

theorem Bounded.cut (h : Bounded G H D) (a : X ⊆ H) (b : Y ⊆ H) :
    cross G X Y ≤ D*X.card := by
  refine (cross_mono G X b).trans ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ m => h _ (a m)

variable [DecidableEq V]

def Expands (G : SimpleGraph V) (H : Finset V) (p : ℝ) :=
  ∀ X ⊆ H, 2*X.card ≤ H.card → p*X.card ≤ cross G X (H \ X)

theorem compl_card (s : X ⊆ H) : X.card + (H \ X).card = H.card := by
  rw [card_sdiff_of_subset s]
  have := card_le_card s
  omega

theorem complement (s : X ⊆ H) : (X.card : ℝ) + (H \ X).card = H.card := by
  exact_mod_cast compl_card s

theorem Expands.two_thirds (h : Expands G H p) (pos : 0 ≤ p) (s : X ⊆ H)
    (b : 3*X.card ≤ 2*H.card) : p/2 * X.card ≤ cross G X (H \ X) := by
  rcases le_total (2*X.card) H.card with l|l
  · have nn := mul_nonneg pos (Nat.cast_nonneg (α := ℝ) X.card)
    linarith only [nn,h X s l]
  have z := compl_card s
  have c : (X.card:ℝ) ≤ 2*((H \ X).card:ℝ) := by
    exact_mod_cast (by omega : X.card ≤ 2*(H \ X).card)
  have e := h (H \ X) sdiff_subset (by omega)
  have back : H \ (H \ X) = X := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun a => by by_contra b; exact a.2 ⟨a.1,b⟩, fun b => ⟨s b,fun a => a.2 b⟩⟩
  rw [back,cross_swap] at e
  linarith only [e,mul_le_mul_of_nonneg_left c pos]

theorem cut_union (G : SimpleGraph V) (H : Finset V) (s : Y ⊆ H \ X) :
    cross G (X ∪ Y) (H \ (X ∪ Y)) ≤ cross G X (H \ X) + cross G Y ((H \ X) \ Y) := by
  have off : Disjoint X Y := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (s b)).2 a
  have eq : H \ (X ∪ Y) = (H \ X) \ Y := by
    ext x
    simp [not_or,and_assoc]
  rw [eq,cross,sum_union off]
  exact add_le_add (cross_mono G X sdiff_subset) le_rfl

end
end AHC.Cells
