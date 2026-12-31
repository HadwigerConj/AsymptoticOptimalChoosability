import AsymptoticHadwiger.SubsetPrice
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {S : Names} {D : Finset Names} {μ ν : Names → ℝ} {g : ℕ → ℝ}
  {R : Names → Prop} {K L z s : ℝ}

def throughSet (S : Names) (μ : Names → ℝ) (I : Names) :=
  ∑ Q ∈ S.powerset, if I ⊆ Q then μ Q else 0

structure FixedMass (S : Names) (R : Names → Prop) (g : ℕ → ℝ)
    (K : ℝ) (μ : Names → ℝ) : Prop where
  nn : ∀ Q ∈ S.powerset, 0 ≤ μ Q
  support : ∀ Q ∈ S.powerset, μ Q ≠ 0 → R Q
  total : (∑ Q ∈ S.powerset, μ Q) = K
  exactAt : ∀ i ∈ S, throughSet S μ {i} = g i

theorem through_add (S : Names) (μ ν : Names → ℝ) (I : Names) :
    throughSet S (μ+ν) I = throughSet S μ I + throughSet S ν I := by
  simp only [throughSet,Pi.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem through_scale (S : Names) (μ : Names → ℝ) (a : ℝ) (I : Names) :
    throughSet S (a • μ) I = a * throughSet S μ I := by
  simp only [throughSet,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem FixedMass.scale (h : FixedMass S R g K μ) {a : ℝ} (ha : 0 ≤ a) :
    FixedMass S R (a • g) (a*K) (a • μ) := by
  refine ⟨fun Q m => mul_nonneg ha (h.nn Q m),
    fun Q m n => h.support Q m (fun e => n (by simp [e])),?_,?_⟩
  · simp [← mul_sum,h.total]
  · intro i hi
    rw [through_scale,h.exactAt _ hi]
    rfl

theorem FixedMass.add {g' : ℕ → ℝ} {K' : ℝ} (h : FixedMass S R g K μ)
    (u : FixedMass S R g' K' ν) : FixedMass S R (g+g') (K+K') (μ+ν) := by
  refine ⟨fun Q m => add_nonneg (h.nn Q m) (u.nn Q m),?_,?_,?_⟩
  · intro Q m n
    by_cases e : μ Q = 0
    · exact u.support Q m (by simpa [e] using n)
    exact h.support Q m e
  · simp [sum_add_distrib,h.total,u.total]
  · intro i hi
    rw [through_add,h.exactAt _ hi,u.exactAt _ hi]
    rfl

theorem FixedMass.le_total (h : FixedMass S R g K μ) (I : Names) :
    throughSet S μ I ≤ K := by
  apply le_trans _ h.total.le
  exact sum_le_sum fun Q m => by split; exact le_rfl; exact h.nn _ m

theorem FixedMass.through_price (h : FixedMass S R g K μ)
    (size : ∀ I ∈ D, 2 ≤ I.card) (len : ∀ Q, R Q → (Q.card:ℝ) ≤ L)
    (hz : 0 ≤ z) (small : L*z ≤ 1) :
    ∑ I ∈ D, price z I * throughSet S μ I ≤ K * (L^2*z) := by
  unfold throughSet
  simp only [mul_sum]
  rw [sum_comm,← h.total,sum_mul]
  apply sum_le_sum
  intro Q hQ
  by_cases e : μ Q = 0
  · simp [e]
  have b := row_price hz size small (len Q (h.support Q hQ e))
  apply le_trans _ (mul_le_mul_of_nonneg_left b (h.nn Q hQ))
  rw [mul_sum]
  exact sum_le_sum fun I _ => by split <;> simp [mul_comm]

theorem through_zero (L : Names)
    (avoid : ∀ Q ∈ S.powerset, μ Q ≠ 0 → ¬ L ⊆ Q) : throughSet S μ L = 0 := by
  apply sum_eq_zero
  intro Q m
  split
  · rename_i a
    exact not_ne_iff.mp (fun u => avoid Q m u a)
  exact rfl

def Robust (S : Names) (R : Names → Prop) (g : ℕ → ℝ) (K : ℝ)
    (D : Finset Names) (q b : ℝ) : Prop :=
  ∀ A ⊆ D, (∑ I ∈ A, price q I) ≤ b →
    ∃ μ, FixedMass S R g K μ ∧ ∀ I ∈ A, throughSet S μ I = 0

theorem Robust.stack (rob : Robust S R g K D (s*z) (2*K*(L^2*z)))
    (size : ∀ I ∈ D, 2 ≤ I.card) (len : ∀ Q, R Q → (Q.card:ℝ) ≤ L)
    (hz : 0 ≤ z) (small : L*z ≤ 1) (pos : 0 ≤ K)
    {m : ℕ} (mp : 0 < (m:ℝ)) (cap : ∀ I ∈ D, 2*K ≤ m * price s I)
    (n : ℕ) (nm : n ≤ m) :
    ∃ μ, FixedMass S R ((n:ℝ) • g) (n*K) μ ∧
      ∀ I ∈ D, throughSet S μ I ≤ m * price s I := by
  classical
  induction n with
  | zero =>
    refine ⟨0,⟨by simp,by simp,by simp,by simp [throughSet]⟩,?_⟩
    intro I hI
    simp only [throughSet,Pi.zero_apply,ite_self,sum_const_zero]
    linarith only [pos,cap _ hI]
  | succ n ih =>
    obtain ⟨μ,h,b⟩ := ih (Nat.le_of_succ_le nm)
    let A := D.filter fun I => m * price s I ≤ 2 * throughSet S μ I
    have sub : A ⊆ D := filter_subset _ _
    have paid : ∑ I ∈ A, price (s*z) I ≤ 2*K*(L^2*z) := by
      apply le_of_mul_le_mul_left _ mp
      rw [mul_sum]
      calc
        _ ≤ ∑ I ∈ A, 2 * (price z I * throughSet S μ I) := by
          apply sum_le_sum
          intro I hI
          have u := mul_le_mul_of_nonneg_left (mem_filter.mp hI).2
            (show 0 ≤ price z I from pow_nonneg hz _)
          rw [price,mul_pow]
          unfold price at *
          linarith only [u]
        _ = 2 * ∑ I ∈ A, price z I * throughSet S μ I := by rw [mul_sum]
        _ ≤ 2 * ((n:ℝ)*K*(L^2*z)) := mul_le_mul_of_nonneg_left
          (h.through_price (fun I i => size I (sub i)) len hz small) (by norm_num)
        _ ≤ _ := by
          have c : (n:ℝ) ≤ m := by exact_mod_cast Nat.le_of_succ_le nm
          linarith only [mul_le_mul_of_nonneg_right c (show 0 ≤ K*(L^2*z) by positivity)]
    obtain ⟨ν,u,off⟩ := rob A sub paid
    refine ⟨μ+ν,?_,?_⟩
    · rw [Nat.cast_succ,add_smul,one_smul,add_mul,one_mul]
      exact h.add u
    intro I hI
    rw [through_add]
    by_cases a : I ∈ A
    · rw [off I a,add_zero]
      exact b _ hI
    have e : ¬ (m:ℝ) * price s I ≤ 2 * throughSet S μ I := fun le => a (mem_filter.mpr ⟨hI,le⟩)
    linarith only [e,cap _ hI,u.le_total I]

end
end AHC.State
