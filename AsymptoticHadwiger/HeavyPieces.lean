import AsymptoticHadwiger.HeavyPaths
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


/-- Quantitative bound at an anchor for disjoint connected sets missing
one of the labels at the anchor. -/
theorem Growth.piece_count (g : Growth G U w hit r)
    (m : a ∈ U) (see : hit i a)
    (pieces : ∀ S ∈ D', S ⊆ U ∧ Joined G S ∧
      (∃ v ∈ S, G.Adj a v) ∧ (∃ v ∈ S, h ≤ w v))
    (miss : ∀ S ∈ D', ∀ v ∈ S, ¬hit i v)
    (apart : ∀ S ∈ D', ∀ T ∈ D', S ≠ T → ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬G.Adj x y) :
    (r-1) * (D'.card * h) < 2*w a := by
  obtain ⟨T,t,j,b,X,s,k,p⟩ := combine_paths pieces apart g.positive
  have u : T ⊆ U := by
    intro x v
    obtain ⟨S,d,h⟩ := mem_biUnion.mp (t v)
    exact (pieces S d).1 h
  have n (x) (l : x ∈ T) : ¬hit i x := by
    obtain ⟨S,d,h⟩ := mem_biUnion.mp (t l)
    exact miss S d x h
  have e := g.grow _ (insert_subset m u) j i ⟨a,mem_insert_self _ _,see⟩ _
    (s.trans (subset_insert _ _)) k (fun _ l => n _ (s l))
  rw [sum_insert (show a ∉ T from fun l => n a l see)] at e
  have f := g.factor
  linarith only [e,mul_le_mul_of_nonneg_left b (by linarith only [f] : 0 ≤ r-1),
    mul_le_mul_of_nonneg_left p (by linarith only [f] : 0 ≤ 1+r)]

theorem Growth.few_heavy (g : Growth G U w hit (1+δ))
    (m : a ∈ U) (see : hit i a)
    (pieces : ∀ S ∈ D', S ⊆ U ∧ Joined G S ∧
      (∃ v ∈ S, G.Adj a v) ∧ (∃ v ∈ S, δ*w a/3 ≤ w v))
    (miss : ∀ S ∈ D', ∀ v ∈ S, ¬hit i v)
    (apart : ∀ S ∈ D', ∀ T ∈ D', S ≠ T → ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬G.Adj x y) :
    D'.card < ⌈7/δ^2⌉₊ := by
  have l := g.piece_count m see pieces miss apart
  have pos := g.positive a m
  have d : 0 < δ := by linarith only [g.factor]
  have k : (D'.card:ℝ) * δ^2 < 6 := by
    apply lt_of_mul_lt_mul_right _ pos.le
    linarith only [l]
  exact Nat.lt_ceil.mpr ((lt_div_iff₀ (by positivity : 0 < δ^2)).mpr (by linarith))
end
end AHC.Path
