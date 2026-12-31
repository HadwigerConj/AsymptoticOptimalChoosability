import AsymptoticHadwiger.TileSampling

namespace AHC.Cells.Tiling
open Finset Coin Real
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  {T H S U W : Finset V} {d m : ℕ} {a b c θ ξ N : ℝ} {r : V → ℝ}
  (P : Tiling F T d a b) {x y : V}

def out (x : V) := T.filter (P.arc x)

omit [Fintype V] in
theorem out_size (z : 0 ≤ b) (x : V) : ((P.out x).card:ℝ) ≤ b := by
  by_cases h : x ∈ T
  · exact P.limit x h
  have e : P.out x = ∅ :=
    eq_empty_of_forall_notMem fun y m => h (P.edges x y (mem_filter.mp m).2).1
  simpa only [e,card_empty,Nat.cast_zero] using z

omit [Fintype V] [DecidableEq V] in
theorem out_off (x : V) : Disjoint (P.out x) (P.cell x) := by
  apply disjoint_left.mpr
  intro y h l
  obtain ⟨v,_,_,e⟩ := P.edges x y (mem_filter.mp h).2
  exact e (P.same x v y l)

namespace Sampling
variable {P} (R : P.Sampling G S m r)

theorem pair (nn : 0 ≤ c) (cap : ∀ x ∈ S, r x ≤ c)
    (x y : V) (gap : x ∉ T ∨ y ∉ P.cell x) :
    prob univ R.draw.law (fun A => x ∈ R.raw A ∧ y ∈ R.raw A) ≤
      chance univ R.draw.law R.raw x * c := by
  have a : 0 ≤ chance univ R.draw.law R.raw x := prob_nn R.draw.valid _
  by_cases h : x ∈ S ∩ T ∧ y ∈ S ∩ T
  · have xt := (mem_inter.mp h.1).2
    obtain ⟨ys,yt⟩ := mem_inter.mp h.2
    have ne : P.cell x ≠ P.cell y := fun e => gap.elim (fun l => l xt)
      (fun l => l (e.symm ▸ P.mem y yt))
    rw [independent _ (subset_univ _) (R.read x) (R.read y) (Copies.apart ne univ)]
    apply mul_le_mul_of_nonneg_left _ a
    change chance univ R.draw.law R.raw y ≤ _
    rw [R.raw_prob,if_pos h.2]
    exact cap y ys
  have e : ∀ A, ¬(x ∈ R.raw A ∧ y ∈ R.raw A) :=
    fun A k => h ⟨((R.raw_mem A).mp k.1).1,((R.raw_mem A).mp k.2).1⟩
  simp only [prob,flag,if_neg (e _),avg_const]
  exact mul_nonneg a nn

theorem trial (z : 0 ≤ b) (nn : 0 ≤ c) (cap : ∀ x ∈ S, r x ≤ c) :
    CellTrial univ R.draw.law R.raw P.out m b c := by
  refine ⟨R.draw.valid,P.out_size z,?_⟩
  intro x
  by_cases h : x ∈ T
  · refine ⟨P.cell x,P.out_off x,?_,fun y n => R.pair nn cap x y (.inr n)⟩
    intro A _
    exact Nat.cast_le.mpr ((card_le_card (R.in_cell A h)).trans
      (R.draw.allowed (P.cell x) A).2.2)
  exact ⟨∅,by simp,by simp,fun y _ => R.pair nn cap x y (.inl h)⟩

def finalSet (A : Finset (Bits V)) := keep P.out (R.raw A)

theorem final_mem (A : Finset (Bits V)) : x ∈ R.finalSet A ↔
    x ∈ R.raw A ∧ ∀ y ∈ P.out x, y ∉ R.raw A := by simp only [finalSet,keep,mem_filter]

theorem below (A : Finset (Bits V)) : R.finalSet A ⊆ S := by
  intro x m
  exact (mem_inter.mp ((R.raw_mem A).mp ((R.final_mem A).mp m).1).1).1

theorem independent_set (compat : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → F.Adj x y)
    (A : Finset (Bits V)) : G.IsIndepSet ↑(R.finalSet A) := by
  intro x a y e ne adj
  obtain ⟨l,h⟩ := (R.final_mem A).mp (show x ∈ R.finalSet A from a)
  obtain ⟨s,k⟩ := (R.final_mem A).mp (show y ∈ R.finalSet A from e)
  obtain ⟨u,f⟩ := (R.raw_mem A).mp l
  obtain ⟨v,g⟩ := (R.raw_mem A).mp s
  obtain ⟨ux,tx⟩ := mem_inter.mp u
  obtain ⟨vy,ty⟩ := mem_inter.mp v
  by_cases eq : P.cell x = P.cell y
  · rw [eq] at f
    exact (R.draw.allowed _ A).2.1 f g ne adj
  rcases P.covers x tx y ty (compat x ux y vy adj) eq with m|m
  · exact h y (mem_filter.mpr ⟨ty,m⟩) s
  exact k x (mem_filter.mpr ⟨tx,m⟩) l

end Sampling
end
end AHC.Cells.Tiling
