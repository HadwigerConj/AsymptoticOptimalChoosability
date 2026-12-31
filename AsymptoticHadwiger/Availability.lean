import AsymptoticHadwiger.SafeChoice
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}


open Real

structure Availability (d : Data) (q y a b : ℝ) (k : ℕ) : Prop where
  nq : 0 ≤ q
  ny : 0 ≤ y
  bound : ∀ S, Ready d q y a 1 S → S.card ≤ k →
    ((avoid d q y 1 S).card:ℝ) ≤ b

theorem available (h : Extremal p F U d) (ny : 0 ≤ y) (nr : 0 ≤ p.ρ)
    (size : (k:ℝ) + k * (y * (p.R * p.ρ))^2 +
      (y * p.R * (a + k) + k * (y^2 * p.R * p.ρ)) ≤ b) :
    Availability d p.q y a b k := by
  refine ⟨p.hq,ny,fun S s small => ?_⟩
  have u := avoid_le h ny zero_lt_one s.sub
  rw [div_one] at u
  have z : (S.card:ℝ) ≤ k := Nat.cast_le.mpr small
  have m : mass d p.q y S ≤ a + k := by linarith only [s.room,z]
  exact u.trans ((by gcongr : (S.card:ℝ) + S.card * (y * (p.R * p.ρ))^2 +
      (y * p.R * mass d p.q y S + S.card * (y^2 * p.R * p.ρ)) ≤
      (k:ℝ) + k * (y * (p.R * p.ρ))^2 +
      (y * p.R * (a + k) + k * (y^2 * p.R * p.ρ))).trans size)

def hits (D : Finset Names) (x : ℕ) := D.filter fun T => x ∈ T

def unhit (D : Finset Names) (x : ℕ) := D.filter fun T => x ∉ T

theorem hit_count (D : Finset Names) (W : Names) :
    ∑ x ∈ W, ((hits D x).card:ℝ) = ∑ T ∈ D, ((W ∩ T).card:ℝ) := by
  calc
    _ = ∑ x ∈ W, ∑ T ∈ D, if x ∈ T then (1:ℝ) else 0 := by
      simp [hits]
    _ = _ := by rw [sum_comm]; simp [sum_ite_mem]

theorem many_hits (nw : W.Nonempty) (rate : 0 < g)
    (s : ∀ T ∈ D, T ⊆ W ∧ W.card * g + b ≤ T.card)
    (small : (A.card:ℝ) ≤ b) :
    ∃ x ∈ W, x ∉ A ∧ ((unhit D x).card:ℝ) ≤ D.card * exp (-g) ∨ D = ∅ := by
  by_cases e : D = ∅
  · obtain ⟨x,m⟩ := nw
    exact ⟨x,m,Or.inr e⟩
  have lb (T) (m : T ∈ D) : W.card * g ≤ (((W \ A) ∩ T).card:ℝ) := by
    have sub : T ⊆ ((W \ A) ∩ T) ∪ A := by
      intro v hv
      by_cases t : v ∈ A
      · exact mem_union_right _ t
      exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(s T m).1 hv,t⟩,hv⟩)
    have c : (T.card:ℝ) ≤ ((W \ A) ∩ T).card + (A.card:ℝ) := by
      exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
    linarith only [c,small,(s T m).2]
  have h := sum_le_sum lb
  rw [sum_const,nsmul_eq_mul,← hit_count] at h
  have pos : (0:ℝ) < W.card := by exact_mod_cast card_pos.mpr nw
  have nd : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  by_contra! no
  have ne : (W \ A).Nonempty := by
    obtain ⟨T,m⟩ := nonempty_iff_ne_empty.mpr e
    have t := (s T m).2
    have z : (A.card:ℝ) < T.card := by nlinarith only [small,t,mul_pos pos rate]
    obtain ⟨x,mx,nx⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp z)
    exact ⟨x,mem_sdiff.mpr ⟨(s T m).1 mx,nx⟩⟩
  have strict : ∑ x ∈ W \ A, ((hits D x).card:ℝ) < ∑ _x ∈ W \ A, D.card * g := by
    apply sum_lt_sum_of_nonempty ne
    intro x mx
    have j := (no x (mem_sdiff.mp mx).1).1 (mem_sdiff.mp mx).2
    have part : ((hits D x).card:ℝ) + (unhit D x).card = D.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := D) (fun T : Names => x ∈ T)
    linarith only [j,part,mul_le_mul_of_nonneg_left (add_one_le_exp (-g)) nd.le]
  rw [sum_const,nsmul_eq_mul] at strict
  have sub := (Nat.cast_le (α := ℝ)).mpr (card_le_card (show W \ A ⊆ W from sdiff_subset))
  linarith only [h,strict,mul_le_mul_of_nonneg_right sub (mul_nonneg nd.le rate.le)]
end
end AHC.State.Sample
