import AsymptoticHadwiger.EndpointProfile
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}

variable {J' : Set ℕ} {δ : ℝ} {w : ℕ → ℝ}
variable {H Y : Names} {cost : ℝ}

variable {j u : ℕ}

variable {l t : ℕ}

def retained (n l t : ℕ) := Ico 0 (n+1) \ Ico l t

theorem in_retained : i ∈ retained n l t ↔ i ≤ n ∧ (i < l ∨ t ≤ i) := by
  simp only [retained,mem_sdiff,mem_Ico]
  omega

theorem retained_weight (line : Line G P f n) (lo : 1 ≤ l) (lt : l < t) (hi : t ≤ n)
    (even : n%2 = 0)
    (big : AHC.Path.score (w ∘ f) r 1 n ≤ AHC.Path.score (w ∘ f) r l t) :
    ∃ I ⊆ (retained n l t).image f, I ⊆ (parity f n 0).erase (f 0) ∧
      (∑ x ∈ (retained n l t).image f, w x) - (1+r)*(∑ x ∈ I, w x) ≤ w (f 0) - r*w (f n) := by
  let R := retained n l t
  let E := R.filter fun i => i%2 = 0
  have inj : Set.InjOn f (↑R : Set ℕ) :=
    fun _ m _ b => line.inj _ (in_retained.mp m).1 _ (in_retained.mp b).1
  have sub : E ⊆ R := filter_subset _ _
  have er : E.image f ⊆ R.image f := image_subset_image sub
  have m : f 0 ∈ E.image f := mem_image_of_mem f
    (mem_filter.mpr ⟨in_retained.mpr ⟨Nat.zero_le _,Or.inl lo⟩,rfl⟩)
  refine ⟨(E.image f).erase (f 0),(erase_subset _ _).trans er,erase_subset_erase _ ?_,?_⟩
  · intro x h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    exact in_parity.mpr ⟨i,(in_retained.mp (sub a)).1,(mem_filter.mp a).2,rfl⟩
  have id : (∑ i ∈ R, step (w ∘ f) r i) =
      (∑ x ∈ R.image f, w x) - (1+r)*(∑ x ∈ E.image f, w x) := by
    rw [sum_image inj,sum_image (inj.mono (show (↑E : Set ℕ) ⊆ ↑R from sub))]
    unfold E
    rw [sum_filter,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [step,Function.comp_apply]
    split <;> ring
  have split : (∑ i ∈ R, step (w ∘ f) r i) + AHC.Path.score (w ∘ f) r l t =
      AHC.Path.score (w ∘ f) r 0 (n+1) :=
    sum_sdiff (Ico_subset_Ico (Nat.zero_le l) (by omega : t ≤ n+1))
  have ends : AHC.Path.score (w ∘ f) r 0 (n+1) =
      -(r*w (f 0)) + (AHC.Path.score (w ∘ f) r 1 n + -(r*w (f n))) := by
    unfold AHC.Path.score
    rw [sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ n),sum_Ico_succ_top (by omega : 1 ≤ n)]
    simp only [step,Function.comp_apply,even,if_true,Nat.zero_mod]
  rw [id,ends,← add_sum_erase _ _ m] at split
  change (∑ x ∈ R.image f, w x) - _ ≤ _
  linarith only [split,big]
end
end AHC.State.Sample
