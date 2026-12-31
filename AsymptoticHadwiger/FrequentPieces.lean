import AsymptoticHadwiger.ClassPartition
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {B' A R : Names} {D E : Finset Names} {K : ℕ → Names}

namespace Classes

def cuts (K : ℕ → Names) (z : ℝ) (D : Finset Names) :=
  D.biUnion fun R => R \ frequent K R (z^948)

theorem cut_count (big : 3000 ≤ z) (ix : Index p d z L C K)
    (num : (D.card:ℝ) ≤ z^2) (inside : ∀ R ∈ D, R ⊆ C) :
    ((cuts K z D).card:ℝ) ≤ z^951 := by
  have pos : 0 < z := by linarith
  have b := sum_le_sum (s:=D) fun R m => cost (by positivity : 0 ≤ z^948) (inside R m) ix.count
  rw [sum_const,nsmul_eq_mul] at b
  have g := b.trans (mul_le_mul_of_nonneg_right num (by positivity))
  rw [← pow_succ',← pow_add] at g
  apply le_trans _ g
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

theorem prune (big : 3000 ≤ z) (ix : Index p d z L C K) (wc : W ⊆ C)
    (num : (D.card:ℝ) ≤ z^2) (small : D.card ≤ ⌈1/p.β⌉₊)
    (s : S ⊆ W) (loss : ((W \ S).card:ℝ) ≤ z^990)
    (a : StrongParts d.G S D (z^980/2) (z^960)) :
    Pieces p d z L W ((W \ S) ∪ cuts K z D) (D.image fun R => frequent K R (z^948)) := by
  have old := a.1
  have u (R) (m : R ∈ D) : R ⊆ W := (old.closed R m).1.trans s
  have inc (R) (m : R ∈ D) : R ⊆ C := (u R m).trans wc
  have cut := cut_count big ix num inc
  have le : 1 ≤ z := by linarith only [big]
  refine ⟨?_,card_image_le.trans small,?_,?_,?_,?_,?_,?_⟩
  · have b : (((W \ S) ∪ cuts K z D).card:ℝ) ≤ ((W \ S).card:ℝ) +
        ((cuts K z D).card:ℝ) := by exact_mod_cast card_union_le _ _
    linarith only [loss,b,cut,pow_le_pow_right₀ le (by decide : 951 ≤ 990),
      power_gap big (by decide : 990 < 991) (by norm_num : (2:ℝ) ≤ 3000)]
  · intro B m
    obtain ⟨R,h,rfl⟩ := mem_image.mp m
    exact sub.trans (u _ h)
  · intro x m e
    obtain ⟨n,b⟩ := notMem_union.mp e
    have t : x ∈ S := by_contra fun l => n (mem_sdiff.mpr ⟨m,l⟩)
    obtain ⟨R,h,k⟩ := old.cover x t
    exact ⟨_,mem_image_of_mem _ h,by_contra fun q =>
      b (mem_biUnion.mpr ⟨R,h,mem_sdiff.mpr ⟨k,q⟩⟩)⟩
  · intro B m A h ne x b y l
    obtain ⟨R,k,rfl⟩ := mem_image.mp m
    obtain ⟨T,t,rfl⟩ := mem_image.mp h
    have d : R ≠ T := fun e => ne (by rw [e])
    exact ⟨fun e => disjoint_left.mp (old.apart _ k _ t d) (sub b) (e.symm ▸ sub l),
      old.separated k t d (sub b) (sub l)⟩
  · intro B m
    obtain ⟨R,k,rfl⟩ := mem_image.mp m
    apply region big (inc _ k) ix
    exact ⟨(inc R k).trans ix.inside,old.ne R k,fun x b =>
      le_trans (by linarith only [power_gap big (by decide : 960 < 980) (by norm_num : (2:ℝ) ≤ 3000)]) ((a.2 _ k).1 x b),(a.2 _ k).2⟩
  · rintro B m i _ ⟨x,h⟩
    obtain ⟨R,k,rfl⟩ := mem_image.mp m
    exact (frequencies big (inc _ k) ix (mem_filter.mp h).1).2 i (mem_filter.mp h).2
  intro B m x h
  obtain ⟨R,k,rfl⟩ := mem_image.mp m
  exact (frequencies big (inc _ k) ix h).1

end Classes
end
end AHC.State.Sample
