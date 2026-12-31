import AsymptoticHadwiger.Connections
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


/-- For a minimal cover it suffices to test a single lightest member.
If the first test holds, the cover has at most three vertices. -/
theorem no_small_cover (miss : F.Nonempty) (hp : 0 < h)
    (no : ∀ x ∈ T, ¬Meets hit F {x})
    (bounds : ∀ K ⊆ T, Meets hit F K →
      (∀ u ∈ K, ∃ i ∈ F, PrivateAt hit K u i) →
      2*h < ∑ u ∈ K, w u ∧
      ∀ x ∈ K, (∑ u ∈ K.erase x, w u) < w x + h ∧
        (K.card ≤ 3 → (∑ u ∈ K.erase x, w u) < h)) :
    ¬Meets hit F T := by
  classical
  intro all
  let good := T.powerset.filter (Meets hit F)
  have t : T ∈ good := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,all⟩
  obtain ⟨K,m,opt⟩ := exists_min_image good Finset.card ⟨T,t⟩
  obtain ⟨s,b⟩ := mem_filter.mp m
  have sub := mem_powerset.mp s
  have privateAt (x) (a : x ∈ K) : ∃ i ∈ F, PrivateAt hit K x i := by
    have n : ¬Meets hit F (K.erase x) := fun p =>
      (card_lt_card (erase_ssubset a)).not_ge (opt _
        (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),p⟩))
    unfold Meets at n
    push Not at n
    obtain ⟨i,l,e⟩ := n
    have uniq (v) (h : v ∈ K) (y : hit i v) : v = x :=
      by_contra fun ne => e _ (mem_erase.mpr ⟨ne,h⟩) y
    obtain ⟨u,uk,k⟩ := b i l
    exact ⟨i,l,uniq u uk k ▸ k,uniq⟩
  obtain ⟨i,fi⟩ := miss
  obtain ⟨u,uk,_⟩ := b i fi
  obtain ⟨x,xk,low⟩ := exists_min_image K w ⟨u,uk⟩
  have size : 2 ≤ K.card := by
    by_contra! bad
    have eq : K = {x} := Subset.antisymm
      (fun y h => mem_singleton.mpr (card_le_one.mp (by omega : K.card ≤ 1) _ h _ xk))
      (singleton_subset_iff.mpr xk)
    exact no x (sub xk) (eq ▸ b)
  obtain ⟨l,q⟩ := bounds K sub b privateAt
  obtain ⟨e,f⟩ := q x xk
  have wgt := sum_le_sum (s:=K) (fun t m => low t m)
  rw [sum_const,nsmul_eq_mul] at wgt
  have rem := add_sum_erase K w xk
  have pos : 0 < w x := by linarith only [rem,e,l,hp]
  have small : K.card ≤ 3 := by
    by_contra! bad
    have c : (4:ℝ) ≤ K.card := by exact_mod_cast (show 4 ≤ K.card by omega)
    linarith only [mul_le_mul_of_nonneg_right c pos.le,wgt,rem,e,l]
  have c : (2:ℝ) ≤ K.card := by exact_mod_cast size
  linarith only [mul_le_mul_of_nonneg_right c pos.le,wgt,rem,f small,l]
end
end AHC.Path
