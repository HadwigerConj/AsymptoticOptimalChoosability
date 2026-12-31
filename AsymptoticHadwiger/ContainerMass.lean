import AsymptoticHadwiger.Weighted
import Mathlib.Data.Finset.Powerset

/-! A variant of the algorithm of Campos and Samotij, Towards an optimal
hypergraph container lemma, Section 3, doi:10.1007/s00493-026-00214-1.
We insert uncovered edges as needed, allowing a single run on a family
whose edges have different sizes. -/
namespace AHC.Containers
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {U E L T I : Finset V} {H A F : Finset (Finset V)}
    {m s k : ℕ} {q τ : ℝ}

def mass (q : ℝ) (A : Finset (Finset V)) := ∑ E ∈ A, q^E.card

def avoids (A : Finset (Finset V)) (I : Finset V) := ∀ E ∈ A, ¬E ⊆ I

def part (A : Finset (Finset V)) (s : ℕ) (L : Finset V) :=
  A.filter fun E => E.card = s ∧ L ⊂ E

@[simp] theorem mem_part : E ∈ part A s L ↔ E ∈ A ∧ E.card = s ∧ L ⊂ E := by
  simp [part]

structure Parameters (m : ℕ) (q τ : ℝ) : Prop where
  pos : 0 < q
  small : q ≤ τ
  slack : 4*(m+1:ℝ)*τ ≤ 1

structure Valid (U : Finset V) (m : ℕ) (A : Finset (Finset V)) (q τ : ℝ) : Prop where
  edges : ∀ E ∈ A, E ⊆ U ∧ E.Nonempty ∧ E.card ≤ m
  minimal : ∀ E ∈ A, ∀ L ∈ A, ¬ L ⊂ E
  limit : ∀ L : Finset V, L.Nonempty → ∀ s, mass q (part A s L) ≤ 2*τ*q^L.card

omit [DecidableEq V] in
theorem mass_nonneg (h : 0 ≤ q) (A : Finset (Finset V)) : 0 ≤ mass q A :=
  sum_nonneg fun _ _ => pow_nonneg h _

omit [DecidableEq V] in
theorem mass_mono (h : 0 ≤ q) (sub : F ⊆ A) : mass q F ≤ mass q A :=
  sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => pow_nonneg h _

theorem mass_union (h : 0 ≤ q) (A F : Finset (Finset V)) :
    mass q (A ∪ F) ≤ mass q A + mass q F := by
  have eq : mass q (A ∪ F) + mass q (A ∩ F) = mass q A + mass q F :=
    sum_union_inter
  linarith only [eq,mass_nonneg h (A ∩ F)]

theorem charge {ι : Type} (h : 0 ≤ q) (D : Finset ι) (f : ι → Finset (Finset V))
    (covered : ∀ E ∈ A, ∃ i ∈ D, E ∈ f i) :
    mass q A ≤ ∑ i ∈ D, mass q (f i) := by
  unfold mass
  calc
    _ ≤ ∑ E ∈ A, ∑ i ∈ D, if E ∈ f i then q^E.card else 0 := by
      refine sum_le_sum ?_
      intro E m
      obtain ⟨i,k,l⟩ := covered E m
      simpa only [if_pos l] using single_le_sum
        (f:=fun j => if E ∈ f j then q^E.card else 0)
        (fun _ _ => by split <;> positivity) k
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact mass_mono h fun _ k => (mem_filter.mp k).2

theorem Valid.above (ok : Valid U m A q τ) (p : Parameters m q τ) (ne : L.Nonempty) :
    mass q (A.filter fun E => L ⊂ E) ≤ q^L.card/2 := by
  refine (charge p.pos.le (range (m+1)) (fun s => part A s L) ?_).trans ?_
  · intro E b
    obtain ⟨a,c⟩ := mem_filter.mp b
    exact ⟨E.card,mem_range.mpr (Nat.lt_succ_of_le (ok.edges _ a).2.2),mem_part.mpr ⟨a,rfl,c⟩⟩
  apply le_trans (sum_le_sum fun s _ => ok.limit L ne s)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_right p.slack (pow_nonneg p.pos.le L.card)]

theorem Valid.total (ok : Valid U m A q τ) (p : Parameters m q τ) :
    mass q A ≤ 2*q*U.card := by
  refine (charge p.pos.le U (fun v => A.filter fun E => v ∈ E) ?_).trans ?_
  · intro E m
    obtain ⟨s,⟨x,b⟩,_⟩ := ok.edges E m
    exact ⟨x,s b,mem_filter.mpr ⟨m,b⟩⟩
  calc
    _ ≤ ∑ _v ∈ U, 2*q := by
      refine sum_le_sum ?_
      intro v _
      have z := ok.above p (singleton_nonempty v)
      have sub : (A.filter fun E => v ∈ E) ⊆ {{v}} ∪ (A.filter fun E => {v} ⊂ E) := by
        intro E e
        obtain ⟨m,k⟩ := mem_filter.mp e
        rcases (singleton_subset_iff.mpr k).eq_or_ssubset with rfl|l
        · simp
        exact mem_union_right _ (mem_filter.mpr ⟨m,l⟩)
      apply (mass_mono p.pos.le sub).trans
      apply (mass_union p.pos.le _ _).trans
      rw [show mass q ({{v}} : Finset (Finset V)) = q by simp [mass]]
      simp only [card_singleton,pow_one] at z
      linarith only [z,p.pos]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
end
end AHC.Containers
