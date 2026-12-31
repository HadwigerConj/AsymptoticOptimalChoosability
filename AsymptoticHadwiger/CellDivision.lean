import AsymptoticHadwiger.CellMerge
import AsymptoticHadwiger.CellBalanced

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Real
variable [DecidableEq V]

theorem shrink_log {m n : ℕ} (m0 : 0 < m) (l : 3*m ≤ 2*n) :
    log m ≤ log n - 1/3 := by
  have p : 0 < (m:ℝ) := by exact_mod_cast m0
  have q : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have z := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at z
  have u : (m:ℝ)/n ≤ 2/3 := by
    rw [div_le_iff₀ q]
    linarith only [show (3:ℝ)*m ≤ 2*n by exact_mod_cast l]
  linarith only [z,u]

theorem merge_charge {m n k : ℕ} (h : 0 ≤ p) (size : m+n = k)
    (x : 0 < m) (y : 0 < n) (a : 3*m ≤ 2*k) (b : 3*n ≤ 2*k) :
    6*p*m*log m + 6*p*n*log n + 2*(p*k) ≤ 6*p*k*log k := by
  have l := mul_le_mul_of_nonneg_left (shrink_log x a) (by positivity : 0 ≤ 6*p*m)
  have u := mul_le_mul_of_nonneg_left (shrink_log y b) (by positivity : 0 ≤ 6*p*n)
  subst k
  push_cast at l u ⊢
  linarith only [l,u]

/-- Recurse on both sides of every balanced cut. The cost counts
each edge joining distinct parts twice. -/
theorem divide (G : SimpleGraph V) (H : Finset V) (nn : 0 ≤ a) (pos : 0 ≤ p)
    (cut : ∀ S ⊆ H, a < S.card → Balanced G S p) :
    ∃ c, Small H c a ∧ cost G H c ≤ 6*p*H.card*log H.card := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases small : (H.card:ℝ) ≤ a
    · have nonneg := mul_nonneg (show 0 ≤ 6*p*H.card by positivity)
        (log_natCast_nonneg H.card)
      rcases H.eq_empty_or_nonempty with e|⟨v,m⟩
      · subst H
        exact ⟨id,by constructor <;> simp,by simp [cost]⟩
      refine ⟨fun _ => v,⟨fun _ _ => m,?_⟩,?_⟩
      · intro x _
        simpa using small
      simpa [cost,row] using nonneg
    obtain ⟨X,s,u,b,e⟩ := cut H (Subset.refl _) (lt_of_not_ge small)
    have n : 0 < H.card := by exact_mod_cast nn.trans_lt (lt_of_not_ge small)
    let Y := H \ X
    have size : X.card + Y.card = H.card := compl_card s
    have lt : X ⊂ H := ⟨s,fun bad => by have := card_le_card bad; omega⟩
    have t : Y ⊆ H := sdiff_subset
    have lt' : Y ⊂ H := ⟨t,fun bad => by have := card_le_card bad; omega⟩
    obtain ⟨f,l,cf⟩ := ih X lt (fun _ m => cut _ (m.trans s))
    obtain ⟨g,r,cg⟩ := ih Y lt' (fun _ m => cut _ (m.trans t))
    have off : Disjoint X Y := disjoint_left.mpr fun _ p q => (mem_sdiff.mp q).2 p
    have eq : X ∪ Y = H := union_sdiff_of_subset s
    let c (x : V) := if x ∈ X then f x else g x
    have L : ∀ x ∈ X, c x = f x := fun _ m => if_pos m
    have R : ∀ x ∈ Y, c x = g x := fun _ m => if_neg (mem_sdiff.mp m).2
    have combined := l.combine r off L R
    have total := cost_union G off L R
    rw [eq] at combined total
    refine ⟨c,combined,total.trans ?_⟩
    exact (add_le_add (add_le_add cf cg) (mul_le_mul_of_nonneg_left e (by norm_num))).trans
      (merge_charge pos size (by omega) (by omega) b (by omega))

end
end AHC.Cells
