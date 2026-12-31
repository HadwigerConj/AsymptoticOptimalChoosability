import AsymptoticHadwiger.Path

namespace AHC.Path
open Finset
variable {ι : Type} {n : ℕ} {w : ℕ → ℝ} {r : ℝ} {hit : ι → ℕ → Prop}

theorem Private.restrict {a b x c d : ℕ} (h : Private hit a b x)
    (l : a ≤ c) (u : d ≤ b) : Private hit c d x := by
  obtain ⟨j,hj,h⟩ := h
  exact ⟨j,hj, fun i hi => h i (Ico_subset_Ico l u hi)⟩

theorem score_add (w : ℕ → ℝ) (r : ℝ) {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    score w r a b + score w r b c = score w r a c := by
  unfold score
  rw [sum_Ico_eq_sub _ ab, sum_Ico_eq_sub _ bc, sum_Ico_eq_sub _ (ab.trans bc)]
  linarith

/-- Lemma 10. In the half-open interval [a,b), both a and b−1 are odd.
A first hit from the left (respectively right) is exactly a private label
on the prefix ending there (respectively the suffix beginning there). -/
theorem interval (h : Hyp w r hit n) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ a%2 = 1 ∧ (b-1)%2 = 1 ∧
      score w r 1 n ≤ score w r a b ∧
      ∀ i ∈ Ico a b, ¬Private hit 0 (i+1) i ∧ ¬Private hit i (n+1) i := by
  classical
  have start : score w r 1 1 = 0 := by simp [score]
  have pos := score_pos h
  have ex : ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ score w r 1 n ≤ score w r 1 b :=
    ⟨n,h.len,le_rfl,le_rfl⟩
  let b := Nat.find ex
  obtain ⟨b1,bn,finish⟩ := (show 1 ≤ b ∧ b ≤ n ∧ score w r 1 n ≤ score w r 1 b
    from Nat.find_spec ex)
  have early (i : ℕ) (lo : 1 ≤ i) (hi : i < b) : score w r 1 i < score w r 1 n :=
    lt_of_not_ge fun ge => Nat.find_min ex hi ⟨lo,by omega,ge⟩
  have b2 : 1 < b := by
    by_contra! le
    rw [show b = 1 by omega, start] at finish
    linarith
  let S := (Ico 1 b).filter fun x => score w r 1 x ≤ 0
  have ne : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,b2⟩,start.le⟩⟩
  let a := S.max' ne
  obtain ⟨ma,low⟩ := mem_filter.mp (show a ∈ S from max'_mem S ne)
  obtain ⟨a1,ab⟩ := mem_Ico.mp ma
  have late (i : ℕ) (lo : a < i) (hi : i ≤ b) : 0 < score w r 1 i := by
    rcases hi.eq_or_lt with eq | lt
    · rw [eq]; exact pos.trans_le finish
    exact lt_of_not_ge fun le => lo.not_ge (le_max' S i
      (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,lt⟩,le⟩))
  have odd (i : ℕ) (hi : 1 ≤ i) (hn : i ≤ n)
      (inc : score w r 1 i < score w r 1 (i+1)) : i%2 = 1 := by
    by_contra no
    have even : i%2 = 0 := by omega
    unfold score at inc
    rw [sum_Ico_succ_top hi, show step w r i = -(r*w i) by simp [step,even]] at inc
    linarith only [inc,mul_pos (show 0 < r by linarith [h.factor]) (h.positive i hn)]
  refine ⟨a,b,a1,ab,bn,odd a a1 (by omega) (low.trans_lt (late _ (by omega) ab)),
    odd (b-1) (by omega) (by omega) ?_, ?_, ?_⟩
  · rw [Nat.sub_add_cancel b1]
    exact (early _ (by omega) (by omega)).trans_le finish
  · linarith only [score_add w r a1 ab.le,low,finish]
  intro i hi
  obtain ⟨ai,ib⟩ := mem_Ico.mp hi
  constructor
  · intro first
    have even := private_even h (a := 0) (b := i+1) (x := 0) (y := i)
      (by omega) (by simp) (by simp) (h.left.restrict le_rfl (by omega)) first rfl
    exact (late (i+1) (by omega) ib).not_ge
      (score_neg h (by omega) (mem_Ico.mpr ⟨by omega,lt_add_one i⟩)
        (first.restrict (by omega) le_rfl) even).le
  · intro last
    have even := private_even h (a := i) (b := n+1) (x := n) (y := i)
      le_rfl (mem_Ico.mpr ⟨by omega,lt_add_one n⟩) (mem_Ico.mpr ⟨le_rfl,by omega⟩)
      (h.right.restrict (by omega) le_rfl) last (even_length h)
    have neg := score_neg h (a := i) (b := n) (x := i) (by omega)
      (mem_Ico.mpr ⟨le_rfl,by omega⟩) (last.restrict le_rfl (by omega)) even
    linarith only [neg,early i (by omega) ib,score_add w r (a1.trans ai) (ib.le.trans bn)]

end AHC.Path
