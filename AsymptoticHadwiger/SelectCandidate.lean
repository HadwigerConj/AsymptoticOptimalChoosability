import AsymptoticHadwiger.FirstTable

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {t : ℕ}

def UnseenIn (L : ℕ → ℕ → Prop) (J : Set ℕ) (D : Finset Names) (j : ℕ) :=
  j ∈ J ∧ ∀ W ∈ D, ¬AHC.Path.contact L W j

def SelectedAt (d : Data) (L : ℕ → ℕ → Prop) (J : Set ℕ)
    (pieces : Finset Names) (k v : ℕ) :=
  ∀ D ⊆ pieces, D.card ≤ k → (∃ j, UnseenIn L J D j) →
    ∃ j, UnseenIn L J D j ∧ d.G.Adj v j

set_option maxRecDepth 4096 in
/-- Section 10. One candidate works simultaneously for every list
of at most n₂ pieces. -/
theorem select_candidate (s : SamplingSpace p U (scale t))
    (hd : 0 < δ) (hs : δ ≤ 1/100) (ht : 1 < (t:ℝ))
    (vld : Extremal p F U d) (prof : ProfileRules p d (scale t^120) C L)
    (bc : B ⊆ C) (large : scale t^950 ≤ (B.card:ℝ))
    (active : J ⊆ (↑d.A : Set ℕ)) (sees : ∀ v ∈ B, ∀ j ∈ J, L j v)
    (count : (pieces.card:ℝ) ≤ ⌈(t:ℝ)^(δ^2/25)⌉₊)
    (many : (3:ℝ)^⌈19/δ^2⌉₊ * 2 ≤ scale t) :
    ∃ v ∈ B, SelectedAt d L J pieces ⌈19/δ^2⌉₊ v := by
  have one : 1 < scale t := by linarith only [s.large]
  let k := ⌈19/δ^2⌉₊
  have c : ((shortLists pieces k).card:ℝ) ≤ scale t^762 := by
    have small : (({0} : Names).card:ℝ) ≤ (t:ℝ)^(8*(δ^2/25)) := by
      rw [card_singleton,Nat.cast_one]
      exact Real.one_le_rpow ht.le (by positivity)
    have u := prescription_count ht count small many
      (n:=761) (by simpa using second_prescription_power hd hs)
    rw [card_singleton,Nat.cast_one,one_mul] at u
    have a : ((shortLists pieces k).card:ℝ) ≤ ((pieces.card:ℝ)+1)^k :=
      by exact_mod_cast list_count pieces k
    exact a.trans ((le_mul_of_one_le_right (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans u)
  obtain ⟨Z,sz,ok⟩ := select_witnesses (I:=shortLists pieces k)
    (req:=UnseenIn L J) vld (by positivity : 0 ≤ scale t^120) s.nonneg
    (fun _ _ _ h => active h.1)
  have nr := s.nonneg
  have a := mul_le_mul c s.exception_bound (by positivity) (by positivity)
  rw [← pow_add] at a
  have small := sz.trans a
  obtain ⟨v,m,n⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp
    (small.trans_lt ((pow_lt_pow_right₀ one (by decide : 762+122 < 950)).trans_le large)))
  refine ⟨v,m,?_⟩
  intro D sub size req
  obtain ⟨j,l,o⟩ := ok D (in_shortLists.mpr ⟨sub,size⟩) req
  exact ⟨j,l,prof.actual v (bc m) j (sees v m j l.1) (fun u => n (o u))⟩

end
end AHC.State.Sample
