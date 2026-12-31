import AsymptoticHadwiger.WeightLevels
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
namespace Classes

structure Groups (p : Params) (d : Data) (z δ : ℝ) (C : Names) (κ : ℕ → Names) : Prop where
  sub : C ⊆ d.O
  thin : ((d.O \ C).card:ℝ) ≤ z^992
  count : ((C.image κ).card:ℝ) ≤ (p.t:ℝ)^(8*(δ^2/25))
  own : ∀ v ∈ C, v ∈ κ v
  part : ∀ v ∈ C, ∀ u ∈ κ v, u ∈ C ∧ κ u = κ v ∧ rounded p d u = rounded p d v
  reg : ∀ v ∈ C, Region d (κ v) (z^960)
  size : ∀ v ∈ C, z^980/2 ≤ ((κ v).card:ℝ)

def level (p : Params) (d : Data) (a : ℝ) := d.O.filter fun v => rounded p d v = a

theorem assign (big : 3000 ≤ z) (D : ℝ → Finset Names) (W : ℝ → Names)
    (sub : ∀ a, W a ⊆ level p d a)
    (parts : ∀ a, StrongParts d.G (W a) (D a) (z^980/2) (z^960))
    (count : ∀ a, (D a).card ≤ ⌈1/p.β⌉₊)
    (loss : ∀ a, ((level p d a \ W a).card:ℝ) ≤ z^990)
    (few : ((d.O.image (rounded p d)).card:ℝ) ≤ z)
    (bound : ((d.O.image (rounded p d)).card:ℝ) * ⌈1/p.β⌉₊ ≤ (p.t:ℝ)^(8*(δ^2/25))) :
    ∃ C κ, Groups p d z δ C κ := by
  let R := d.O.image (rounded p d)
  let C := d.O.filter fun x => x ∈ W (rounded p d x)
  have get (x) (m : x ∈ C) := (parts _).1.cover x (mem_filter.mp m).2
  let K := fun x => if m : x ∈ C then (get _ m).choose else ∅
  have info (x) (m : x ∈ C) : K x ∈ D (rounded p d x) ∧ x ∈ K x := by
    unfold K
    rw [dif_pos m]
    exact (get _ m).choose_spec
  have within (x) (m : x ∈ C) := ((parts _).1.closed _ (info _ m).1).1
  have thin : d.O \ C ⊆ R.biUnion (fun a => level p d a \ W a) := by
    intro x m
    obtain ⟨o,u⟩ := mem_sdiff.mp m
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem (rounded p d) o,
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨o,rfl⟩,fun h => u (mem_filter.mpr ⟨o,h⟩)⟩⟩
  have into : C.image K ⊆ R.biUnion D := by
    intro v m
    obtain ⟨x,h,rfl⟩ := mem_image.mp m
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem (rounded p d) (mem_filter.mp h).1,(info x h).1⟩
  have dense (x) (m : x ∈ C) := (parts _).2 _ (info x m).1
  refine ⟨C,K,filter_subset _ _,?_,?_,fun _ m => (info _ m).2,?_,?_,?_⟩
  · have h : ((d.O \ C).card:ℝ) ≤ ↑(∑ a ∈ R, (level p d a \ W a).card) :=
      Nat.cast_le.mpr ((card_le_card thin).trans card_biUnion_le)
    rw [Nat.cast_sum] at h
    have c := h.trans (sum_le_sum (fun a _ => loss a))
    rw [sum_const,nsmul_eq_mul] at c
    refine (c.trans (mul_le_mul_of_nonneg_right few (by positivity))).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith only [big]) (by decide)
  · have h := (card_le_card into).trans (card_biUnion_le.trans
      (sum_le_sum (fun a _ => count a)))
    rw [sum_const,smul_eq_mul] at h
    exact (Nat.cast_le.mpr h).trans (by rw [Nat.cast_mul]; exact bound)
  · intro v m u b
    have h := within v m b
    obtain ⟨o,e⟩ := mem_filter.mp (sub _ h)
    have uc : u ∈ C := mem_filter.mpr ⟨o,by rw [e]; exact h⟩
    refine ⟨uc,?_,e⟩
    have i := (info _ uc).1
    rw [e] at i
    exact by_contra fun n => disjoint_left.mp ((parts _).1.apart _ i _ (info v m).1 n)
      (info _ uc).2 b
  · intro v m
    refine ⟨(within v m).trans ((sub _).trans (filter_subset _ _)),⟨v,(info _ m).2⟩,
      fun x h => le_trans ?_ ((dense _ m).1 x h),(dense _ m).2⟩
    linarith only [power_gap big (by decide : 960 < 980) (by norm_num : (2:ℝ) ≤ 3000)]
  intro v m
  exact ((dense v m).1 v (info _ m).2).trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

end Classes
end
end AHC.State.Sample
