import AsymptoticHadwiger.SampleRows
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical

theorem degree_down (nq : 0 ≤ q) (s : I ⊆ J) (E : Images) :
    degree q E J ≤ degree q E I := by
  induction E using Multiset.induction_on with
  | empty => simp [degree]
  | cons T E ih =>
    simp only [degree,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    apply add_le_add _ ih
    split
    · next m => rw [if_pos (s.trans m)]
    split
    · unfold price; positivity
    exact le_rfl

theorem TestBounds.mixed (h : TestBounds p y z) (s : Sampled d p.q y S)
    (ind : d.G.IsIndepSet ↑S) (miss : ∀ v ∈ S, ¬d.G.Adj v i)
    (safe : ∀ v ∈ S, v ∉ exceptional d p.q y i)
    (le : (S.card:ℝ) ≤ 1/p.β) :
    Pass p.q p.θ d.E (insert i S) := by
  have py : 0 < y := zero_lt_one.trans_le h.py
  have nq := h.pq
  have nz : 0 ≤ 1/(p.q*y) := by positivity
  have small : ((insert i S).card:ℝ) ≤ z^2 := by
    have k : ((insert i S).card:ℝ) ≤ S.card + (1:ℝ) := by exact_mod_cast card_insert_le i S
    linarith only [h.limit,le,k]
  refine pass_of_small h.pq py ((mul_le_mul_of_nonneg_right small nz).trans h.size)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) small 2) nz).trans h.cost) ?_
  intro J sub big
  by_cases m : i ∈ J
  · let K := J.erase i
    have l : K ⊆ S := by
      intro x u
      obtain ⟨e,t⟩ := mem_erase.mp u
      exact (mem_insert.mp (sub t)).resolve_left e
    have c : K.card = J.card-1 := card_erase_of_mem m
    rw [← c]
    by_cases b : 2 ≤ K.card
    · have a := s.light K l
      rw [term,if_pos ⟨b,fun _ u _ v => ind (l u) (l v)⟩] at a
      exact (mul_le_mul_of_nonneg_left (degree_down p.hq (erase_subset i J) d.E)
        (pow_nonneg py.le _)).trans a.le
    have ke : K.card = 1 := by omega
    obtain ⟨x,e⟩ := card_eq_one.mp ke
    have sx := l (show x ∈ K by simp [e])
    have eq : J = {x,i} := by
      calc
        J = insert i K := (insert_erase m).symm
        _ = _ := by rw [e]; ext u; simp [or_comm]
    rw [ke,pow_one,eq]
    exact le_of_not_ge (fun bad => safe x sx (mem_filter.mpr ⟨s.sub sx,miss x sx,bad⟩))
  apply s.low p.hq h.py ind _ big
  intro x u
  exact (mem_insert.mp (sub u)).resolve_left (by rintro rfl; contradiction)
end
end AHC.State.Sample
