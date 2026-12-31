import AsymptoticHadwiger.LocalPartition

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {r d n : ℕ}
  {v w u : V} {A : Finset (Finset V)} {S T : Finset (ℕ × Finset V)}
  {x y : ℕ × Finset V} {P Q : Finset V}

variable {ι : Type} {I : Finset ι} {f : ι → Finset V} {p : ι → ℝ} {ε ζ : ℝ}

def pieces (I : Finset ι) (f : ι → Finset V) := (I.image f).erase ∅

def mass (I : Finset ι) (f : ι → Finset V) (p : ι → ℝ) (P : Finset V) :=
  ∑ i ∈ I, if P = f i then p i else 0

omit [Fintype V] in
theorem mass_sum (I : Finset ι) (f : ι → Finset V) (p : ι → ℝ)
    (B : Finset (Finset V)) :
    ∑ P ∈ B, mass I f p P = ∑ i ∈ I, p i * flag (f i ∈ B) := by
  unfold mass
  rw [sum_comm]
  simp [flag,mul_ite]

omit [Fintype V] in
theorem in_pieces {i : ι} (m : i ∈ I) (b : (f i).Nonempty) : f i ∈ pieces I f :=
  mem_erase.mpr ⟨b.ne_empty,mem_image_of_mem f m⟩

omit [Fintype V] in
theorem through_sum (I : Finset ι) (f : ι → Finset V) (p : ι → ℝ) (v : V) :
    ∑ P ∈ through (pieces I f) v, mass I f p P = ∑ i ∈ I, p i * flag (v ∈ f i) := by
  rw [mass_sum]
  refine sum_congr rfl fun i m => ?_
  have l : f i ∈ through (pieces I f) v ↔ v ∈ f i :=
    ⟨fun t => (mem_filter.mp t).2,fun t => mem_filter.mpr ⟨in_pieces m ⟨v,t⟩,t⟩⟩
  rw [l]

omit [Fintype V] in
theorem near_sum (I : Finset ι) (f : ι → Finset V) (p : ι → ℝ) (v : V) :
    ∑ P ∈ near F r (pieces I f) v, mass I f p P =
      ∑ i ∈ I, p i * flag (∃ w ∈ f i, Close F r v w) := by
  rw [mass_sum]
  refine sum_congr rfl fun i m => ?_
  have l : f i ∈ near F r (pieces I f) v ↔ ∃ w ∈ f i, Close F r v w := by
    rw [mem_near]
    exact ⟨And.right,fun t => ⟨in_pieces m (by obtain ⟨w,h,_⟩ := t; exact ⟨w,h⟩),t⟩⟩
  rw [l]

theorem weighted_partition (pos : 0 < ε) (e : ε ≤ 1) (z : 3*ε ≤ ζ)
    (short : ∀ i ∈ I, Short F d (f i)) (nn : ∀ i ∈ I, 0 ≤ p i)
    (large : ∀ v, 1 ≤ ∑ i ∈ I, p i * flag (v ∈ f i))
    (ratio : ∀ v, (1-ε)*(∑ i ∈ I, p i * flag (∃ w ∈ f i, Close F r v w)) ≤
      ∑ i ∈ I, p i * flag (v ∈ f i)) :
    Nonempty (Partition F r d (d+r+d) ζ) := by
  classical
  apply Weights.partition (A := pieces I f) (wgt := mass I f p) _ pos e z
  constructor
  · exact fun _ m => nonempty_iff_ne_empty.mpr (mem_erase.mp m).1
  · intro P m
    obtain ⟨i,b,rfl⟩ := mem_image.mp (mem_erase.mp m).2
    exact short i b
  · intro P _
    exact sum_nonneg fun i m => ite_nonneg (nn i m) le_rfl
  · intro v
    rw [through_sum]
    exact large v
  · intro v
    rw [through_sum,near_sum]
    exact ratio v

end
end AHC.Local
