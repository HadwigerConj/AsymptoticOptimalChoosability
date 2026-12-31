import AsymptoticHadwiger.AugmentedRows
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {B : Images} {μ : Names → ℝ} {r : ℝ} {Q : Names}

structure Retained (p : Params) (d : Data) (B : Images) (r : ℝ) (Q : Names) : Prop where
  row : Row p d Q
  tight : slack d Q < r
  insert : ∀ P, Pass p.q p.θ d.E P → project P d.E ≤ B → Pass p.q p.θ d.E (P ∪ Q)

def lossBound (p : Params) (r : ℝ) (B : Images) :=
  (p.β / r + p.R / p.θ) * cost p.q B

theorem Augmented.retained (m : Augmented p d B μ) (v : Valid p F U d)
    (a : Admissible p U B) (hr : 0 < r) (ht : 0 < p.θ) :
    ∃ S ⊆ d.live.powerset, (∀ Q ∈ S, Retained p d B r Q) ∧
      value p d - lossBound p r B ≤ ∑ Q ∈ S, μ Q := by
  classical
  let S := d.live.powerset.filter (Retained p d B r)
  refine ⟨S,filter_subset _ _,fun _ h => (mem_filter.mp h).2,?_⟩
  have point (Q) (hQ : Q ∈ d.live.powerset) :
      μ Q ≤ (if Retained p d B r Q then μ Q else 0) +
        μ Q * slack d Q / r + μ Q * loadOn p.q Q B / p.θ := by
    by_cases z : μ Q = 0
    · simp [z]
    have nn := m.nn Q hQ
    obtain ⟨row,pass⟩ := m.support Q hQ z
    have u := div_nonneg (mul_nonneg nn (show 0 ≤ slack d Q from
      sub_nonneg.mpr (v.dual Q row))) hr.le
    have w := div_nonneg (mul_nonneg nn (load_nn p.hq Q B)) ht.le
    split
    · exact (le_add_of_nonneg_right u).trans (le_add_of_nonneg_right w)
    rename_i bad
    rcases lt_or_ge (slack d Q) r with lo|hi
    · have big : p.θ ≤ loadOn p.q Q B := le_of_not_ge fun small =>
        bad ⟨row,lo,fun _ inside inc => pass.insert_set p.hq p.one p.ht inside inc small⟩
      exact le_add_of_nonneg_of_le (add_nonneg le_rfl u)
        ((le_div_iff₀ ht).mpr (mul_le_mul_of_nonneg_left big nn))
    · rw [zero_add]
      exact le_add_of_le_of_nonneg ((le_div_iff₀ hr).mpr (mul_le_mul_of_nonneg_left hi nn)) w
  have z := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← sum_filter] at z
  simp only [div_eq_mul_inv, ← sum_mul, m.slack_eq v] at z
  have big := (m.lower v).trans z
  have b := div_le_div_of_nonneg_right
    (sub_le_iff_le_add'.mpr m.upper) hr.le
  have c := div_le_div_of_nonneg_right (m.integrated_load a) ht.le
  unfold lossBound S
  simp only [div_eq_mul_inv] at b c big ⊢
  linarith only [big,b,c]

theorem Retained.replacement (h : Retained p d B r Q) (v : Valid p F U d)
    {T : Names} (row : Row p d T) :
    ∑ x ∈ T, rounded p d x < (∑ x ∈ Q, rounded p d x) + r + 1 / p.u * Q.card := by
  have z := h.tight
  unfold slack at z
  linarith only [z,(round_sum p d Q).2,(round_sum p d T).1,v.dual T row]

theorem Augmented.hit (m : Augmented p d B μ) {S : Finset Names} (s : S ⊆ d.live.powerset)
    (N : Names) (hit : ∀ Q ∈ S, (Q ∩ N).Nonempty) :
    ∑ Q ∈ S, μ Q ≤ ∑ i ∈ N, due p d i := by
  classical
  let f (i : ℕ) := if i ∈ N then (1:ℝ) else 0
  have point (Q) (hQ : Q ∈ S) : μ Q ≤ μ Q * (∑ i ∈ Q, f i) := by
    have b : (1:ℝ) ≤ (Q ∩ N).card := by exact_mod_cast card_pos.mpr (hit Q hQ)
    simpa [f] using le_mul_of_one_le_right (m.nn Q (s hQ)) b
  apply (sum_le_sum point).trans
  apply (sum_le_sum_of_subset_of_nonneg s (f := fun Q => μ Q * (∑ i ∈ Q, f i))
    (fun Q hQ _ => mul_nonneg (m.nn _ hQ)
      (sum_nonneg (fun _ _ => by unfold f; split <;> simp)))).trans
  rw [m.integrate]
  simp only [f,mul_ite,mul_one,mul_zero,sum_ite_mem]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => (due_pos p d i).le)

end
end AHC.State
