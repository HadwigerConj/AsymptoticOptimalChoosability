import AsymptoticHadwiger.CellWithin

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable [DecidableEq V] {f : V → ℤ} {c l : V → V} {w : V → ℝ} {q : ℝ} {J : ℕ}

def uphill (G : SimpleGraph V) (S : Finset V) (f : V → ℤ) (x : V) :=
  S.filter fun y => G.Adj x y ∧ f x < f y

def outward (G : SimpleGraph V) (S : Finset V) (c : V → V) (f : V → ℤ) (x : V) :=
  (row G S c x).filter fun y => f x ≤ f y

omit [DecidableEq V] in
theorem Groups.uphill_bound (h : Groups S w f q J) (u : 0 < q)
    (d : Bounded G S D) :
    (∑ x ∈ S, w x * ((uphill G S f x).card:ℝ)) ≤ D/q * weight S w := by
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then w y/q else 0 := by
      refine sum_le_sum fun x m => ?_
      rw [mul_comm,← nsmul_eq_mul,← sum_const,uphill,sum_filter]
      refine sum_le_sum fun y b => ?_
      by_cases e : G.Adj x y ∧ f x < f y
      · rw [if_pos e,if_pos e.1,le_div_iff₀ u,mul_comm]
        exact h.across x m y b e.2
      rw [if_neg e]
      exact ite_nonneg (div_nonneg (h.pos _ b).le u.le) le_rfl
    _ ≤ _ := by
      rw [sum_comm,weight,mul_sum]
      refine sum_le_sum fun y b => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have eq : S.filter (fun x => G.Adj x y) = S.filter (G.Adj y) := by
        apply filter_congr
        exact fun _ _ => G.adj_comm _ _
      rw [eq]
      calc
        _ ≤ D*(w y/q) := mul_le_mul_of_nonneg_right (d _ b) (div_nonneg (h.pos _ b).le u.le)
        _ = _ := by ring

theorem outward_bound (G : SimpleGraph V) (S : Finset V) (c : V → V)
    (f : V → ℤ) (x : V) :
    (outward G S c f x).card ≤ (internalRow G S c f x).card + (uphill G S f x).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro y m
  obtain ⟨z,l⟩ := mem_filter.mp m
  obtain ⟨a,b,e⟩ := mem_filter.mp z
  rcases l.eq_or_lt with eq|lt
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨a,eq.symm⟩,b,e⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨a,b,lt⟩)

theorem Groups.outgoing (h : Groups S w f q J) (u : 0 < q) (nn : 0 ≤ p)
    (d : Bounded G S D) (low : ∀ k, Cells.cost G (fibre S f k) c ≤ p*(fibre S f k).card) :
    (∑ x ∈ S, w x * ((outward G S c f x).card:ℝ)) ≤ (q^J*p+D/q)*weight S w := by
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h.cost nn u.le low) (h.uphill_bound u d))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x m => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast outward_bound G S c f x) (h.pos _ m).le

end
end AHC.Cells
