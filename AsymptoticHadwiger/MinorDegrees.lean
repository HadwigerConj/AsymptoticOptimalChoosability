import AsymptoticHadwiger.MinorOrder

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {a b c : V}

variable {J : SimpleGraph V}

def degreeIn (J : SimpleGraph V) (U : Finset V) (x : V) :=
  (U.filter (J.Adj x)).card

omit [DecidableEq V] in
theorem count_eq (p : V → Prop) [DecidablePred p] :
    Records.count U p = (U.filter p).card := by
  unfold Records.count
  apply congrArg Finset.card
  ext w
  simp

omit [DecidableEq V] in
theorem degree_sum (J : SimpleGraph V) (U : Finset V)
    (r : V → ℕ) (inj : Set.InjOn r ↑U) :
    ∑ x ∈ U, (degreeIn J U x:ℝ) = 2 * ∑ x ∈ U, ((Records.next J r U x).card:ℝ) := by
  let later (x y : V) := r x < r y ∧ J.Adj x y
  have eq (x : V) (e : x ∈ U) :
      degreeIn J U x = Records.count U (later x) + Records.count U (fun y => later y x) := by
    have dis : Disjoint (U.filter (later x)) (U.filter fun y => later y x) :=
      disjoint_left.mpr fun _ a b => lt_asymm (mem_filter.mp a).2.1 (mem_filter.mp b).2.1
    unfold degreeIn
    rw [count_eq,count_eq,← card_union_of_disjoint dis]
    apply congrArg Finset.card
    ext y
    simp only [mem_union,mem_filter,later]
    constructor
    · rintro ⟨a,z⟩
      rcases lt_or_gt_of_ne (show r x ≠ r y from fun w => z.ne (inj e a w)) with l|l
      · exact Or.inl ⟨a,l,z⟩
      exact Or.inr ⟨a,l,z.symm⟩
    rintro (⟨a,_,z⟩|⟨a,_,z⟩)
    · exact ⟨a,z⟩
    exact ⟨a,z.symm⟩
  calc
    _ = ∑ x ∈ U, ((Records.count U (later x):ℝ) +
          Records.count U (fun y => later y x)) := by
      exact sum_congr rfl fun x e => by rw [eq x e,Nat.cast_add]
    _ = _ := by
      have equal (x : V) : Records.count U (later x) = (Records.next J r U x).card := by
        unfold Records.count Records.next
        apply congrArg Finset.card
        ext v
        simp [later]
      rw [sum_add_distrib,← Records.double U U later,two_mul]
      simp only [equal]

theorem Represents.total [Fintype V] (h : Represents G J U P) (minor : HadAtMost G t)
    (ht : 0 < t) :
    ∑ x ∈ U, (degreeIn J U x:ℝ) ≤ 2*limit t*U.card := by
  obtain ⟨r,inj,out⟩ := h.order minor ht
  rw [degree_sum J U r inj]
  calc
    _ ≤ 2 * ∑ _x ∈ U, (limit t:ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x e => Nat.cast_le.mpr (out x e)) (by norm_num)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem Represents.high [Fintype V] (h : Represents G J U P) (minor : HadAtMost G t)
    (ht : 0 < t) (d : ℝ) (sub : A ⊆ U)
    (large : ∀ x ∈ A, d ≤ degreeIn J U x) :
    A.card*d ≤ 2*limit t*U.card := by
  calc
    _ = ∑ _x ∈ A, d := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ A, (degreeIn J U x:ℝ) := sum_le_sum large
    _ ≤ ∑ x ∈ U, (degreeIn J U x:ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _
    _ ≤ _ := h.total minor ht
end
end AHC.Levels
