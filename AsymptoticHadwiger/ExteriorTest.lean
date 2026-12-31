import AsymptoticHadwiger.ExteriorRows
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

variable {W : ℕ → Names} {A B E : Images} {P T S Z : Names} {q θ : ℝ}
variable {Y : Names}


def isolates (p : Params) (d : Data) (b : Boundary) (B : Images) :=
  ∀ Q, Row p d Q → Pass p.q p.θ (d.E + keep B) Q → (Q ∩ b.border).card ≤ 1

def bonus (d : Data) (b : Boundary) (W : ℕ → Names) (P : Names) (x : ℕ) :=
  if x ∈ b.border then partWeight d (W x) - partWeight d P else 0

def fee (p : Params) (d : Data) (P : Names) (x : ℕ) :=
  (if x ∈ blocked d P then (1:ℝ) else 0) + incidence p.q x (project P d.E) / p.θ

theorem fee_nn (p : Params) (d : Data) (P : Names) (x : ℕ) : 0 ≤ fee p d P x :=
  add_nonneg (by split <;> norm_num) (div_nonneg (incidence_nn p.hq _ _) p.ht)

theorem partWeight_add (v : Valid p F U d) (r : Row p d (Q ∪ P)) (dis : Disjoint Q P) :
    partWeight d Q + partWeight d P ≤ 1 := by
  rw [partWeight,partWeight,← sum_union dis]
  exact v.dual _ r

theorem Witnesses.weight_test (w : Witnesses p d b W) (a : b.Paired d)
    (v : Valid p F U d) (c : b.Outside d Y) (ht : 0 < p.θ) (inside : P ⊆ b.H)
    (row : Row p d P) (r : Row p (b.exterior d W Y) Q) (unique : (Q ∩ b.border).card ≤ 1)
    (pass : Pass p.q p.θ ((b.exterior d W Y).E + keep (project P d.E)) Q) :
    partWeight d Q + partWeight d P + (∑ x ∈ Q, bonus d b W P x) ≤
      1 + ∑ x ∈ Q, fee p d P x := by
  have out := (c.disjoint a v).mono_left r.sub
  unfold bonus
  rw [sum_ite_mem]
  rcases (Q ∩ b.border).eq_empty_or_nonempty with e|⟨i,hi⟩
  · rw [e,sum_empty,add_zero]
    by_cases small : (∑ x ∈ Q, fee p d P x) < 1
    · have u : ((Q ∩ blocked d P).card:ℝ) + loadOn p.q Q (project P d.E) / p.θ < 1 := by
        simpa only [fee,loadOn,sum_add_distrib,sum_ite_mem,sum_const,nsmul_eq_mul,mul_one,
          div_eq_mul_inv,← sum_mul] using small
      have free : Q ∩ blocked d P = ∅ := by
        by_contra n
        have z := card_pos.mpr (nonempty_iff_ne_empty.mpr n)
        have k : (1:ℝ) ≤ (Q ∩ blocked d P).card := by exact_mod_cast z
        linarith only [u,k,div_nonneg (load_nn p.hq Q (project P d.E)) ht.le]
      have load : loadOn p.q Q (project P d.E) ≤ p.θ := by
        apply (div_le_one ht).mp
        linarith only [u,Nat.cast_nonneg (α := ℝ) (Q ∩ blocked d P).card]
      exact (partWeight_add v (w.join_empty a v c r inside row e free pass load)
        (out.mono_right inside)).trans (le_add_of_nonneg_right
          (sum_nonneg fun _ _ => fee_nn _ _ _ _))
    have z : partWeight d Q ≤ 1 := v.dual _ (w.restore_row a v c r)
    have y : partWeight d P ≤ 1 := v.dual _ row
    linarith only [z,y,small]
  · have eq : Q ∩ b.border = {i} := by
      ext j
      exact ⟨fun h => mem_singleton.mpr (card_le_one.mp unique _ h _ hi),
        fun h => (mem_singleton.mp h).symm ▸ hi⟩
    obtain ⟨u,m⟩ := mem_inter.mp hi
    rw [eq,sum_singleton]
    have h := partWeight_add v (w.join a v c r unique m u) (out.mono_right (w.inside i m))
    linarith only [h,sum_nonneg (s := Q) (fun x _ => fee_nn p d P x)]

def finalData (b : Boundary) (d : Data) (W : ℕ → Names) (Y P : Names) (B : Images) :=
  augment (b.exterior d W Y) (B + project P d.E)

theorem Witnesses.final_test (w : Witnesses p d b W) (a : b.Paired d)
    (v : Valid p F U d) (c : b.Outside d Y) (ht : 0 < p.θ) (inside : P ⊆ b.H)
    (row : Row p d P) (iso : isolates p d b B) (r : Row p (b.finalData d W Y P B) Q) :
    ∑ i ∈ Q, (d.w i + bonus d b W P i - fee p d P i) ≤ 1 - partWeight d P := by
  obtain ⟨z,pass⟩ := row_augment (d := b.exterior d W Y) (B := B + project P d.E) r
  rw [show keep (B + project P d.E) = keep B + keep (project P d.E) from
    Multiset.filter_add _ _ _,← add_assoc] at pass
  have k := iso _ (w.restore_row a v c z) (w.restore_budget a v c z.sub (pass.original p.hq))
  rw [add_assoc,add_comm (keep B),← add_assoc] at pass
  have u := w.weight_test a v c ht inside row z k (pass.original p.hq)
  rw [sum_sub_distrib,sum_add_distrib]
  unfold partWeight at u ⊢
  linarith only [u]
end Boundary

end
end AHC.State
