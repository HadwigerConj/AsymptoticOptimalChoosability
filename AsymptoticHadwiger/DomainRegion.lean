import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.ShortFullSample
import AsymptoticHadwiger.MinimumDegree
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}



open Real Filter

theorem hood_large (big : 3000 ≤ z) (thin : ((d.O \ C).card:ℝ) ≤ z^994)
    (many : z^999 ≤ ((neighbours d i).card:ℝ)) : z^940 ≤ ((hood d.G C i).card:ℝ) := by
  have sub : neighbours d i \ (d.O \ C) ⊆ hood d.G C i := by
    intro v a
    obtain ⟨m,n⟩ := mem_sdiff.mp a
    obtain ⟨b,e⟩ := mem_neighbours.mp m
    exact mem_filter.mpr ⟨by_contra fun out => n (mem_sdiff.mpr ⟨b,out⟩),e.symm⟩
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card sub))
  linarith only [many,thin,ReturnCopy.diff_le (neighbours d i) (d.O \ C),
    pow_le_pow_right₀ (by linarith only [big] : 1 ≤ z) (by decide : 940 ≤ 994),
    power_gap big (by decide : 994 < 999) (by norm_num : (2:ℝ) ≤ 3000)]

theorem domain_region_of_rates {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ C ⊆ d.O, ((d.O \ C).card:ℝ) ≤ z^994 →
      Region d C (z^940) ∧ ∀ i ∈ d.A, z^940 ≤ ((hood d.G C i).card:ℝ) := by
  filter_upwards [eventual_min_degree_of_rates δ hd he rates₀,Boundary.separator_of_rates δ hd (by linarith only [hs]) he rates₀,
    rates₀.big,rates₀.four] with t deg sep big size
  intro ht p z F U d ext sz high C sub thin
  have one : 1 ≤ z := by linarith only [big]
  have eq : z^999 * z = (t:ℝ) := by unfold z; rw [← pow_succ,scale_pow ht]; norm_num
  have le : z^999 ≤ ε*t/4 := by
    have b := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp size) (by positivity : 0 ≤ z^999)
    change z^999 * 4 ≤ z^999*(z*ε) at b
    rw [← mul_assoc,eq] at b
    linarith only [b]
  have conn (A : Names) (s : (A.card:ℝ) ≤ z^940) : Joined d.G (C \ A) := by
    have a : (((d.O \ C) ∪ A).card:ℝ) ≤ ((d.O \ C).card:ℝ)+A.card :=
      by exact_mod_cast card_union_le _ _
    have bound : (((d.O \ C) ∪ A).card:ℝ) ≤ z^999 := by
      linarith only [a,s,thin,pow_le_pow_right₀ one (by decide : 940 ≤ 994),
        power_gap big (by decide : 994 < 999) (by norm_num : (2:ℝ) ≤ 3000)]
    have cut := (sep ht F U d sz ext high).2 _ (bound.trans (by
      unfold z
      rw [scale_pow ht]
      exact rpow_le_rpow_of_exponent_le ht.le (by norm_num)))
    rw [show d.O \ ((d.O \ C) ∪ A) = C \ A by
      apply Finset.ext
      intro v
      constructor
      · intro m
        obtain ⟨o,n⟩ := Finset.mem_sdiff.mp m
        exact Finset.mem_sdiff.mpr ⟨by_contra fun q =>
          n (mem_union_left _ (Finset.mem_sdiff.mpr ⟨o,q⟩)),fun a => n (mem_union_right _ a)⟩
      intro m
      obtain ⟨o,n⟩ := Finset.mem_sdiff.mp m
      exact Finset.mem_sdiff.mpr ⟨sub o,fun q => (mem_union.mp q).elim
        (fun b => (Finset.mem_sdiff.mp b).2 o) n⟩] at cut
    exact cut
  have j := conn ∅ (by simp; positivity)
  rw [sdiff_empty] at j
  obtain ⟨v⟩ := (joined_iff.mp j).nonempty
  refine ⟨⟨sub,⟨_,v.property⟩,fun x h => hood_large big thin
    (le.trans (deg ht F U d ext high x (sub h))),fun A _ => conn A⟩,?_⟩
  intro i m
  refine hood_large big thin (le_trans ?_ (ext.many_neighbours m))
  unfold z
  rw [scale_pow ht]
  exact rpow_le_rpow_of_exponent_le ht.le (by norm_num)

theorem domain_region {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ C ⊆ d.O, ((d.O \ C).card:ℝ) ≤ z^994 →
      Region d C (z^940) ∧ ∀ i ∈ d.A, z^940 ≤ ((hood d.G C i).card:ℝ) :=
  domain_region_of_rates hd hs he (WeightRates.fixed hd he)

end
end AHC.State.Sample
