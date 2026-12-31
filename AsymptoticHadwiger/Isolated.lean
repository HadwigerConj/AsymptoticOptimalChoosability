import AsymptoticHadwiger.LiveEdges
namespace AHC.Matching
open Finset State
noncomputable section
variable {α : Type} {F : Finset α} {V : Names} {e : α → Names}
  {a w : α → ℝ} {q err : ℝ} {r : ℕ}

open Coin Real
variable {l τ : ℝ} {T : Names}
variable {L : ℝ} {S : Finset (α ⊕ ℕ)} {i : α}
variable [DecidableEq α]

open scoped Classical in
def kept (F : Finset α) (e : α → Names) (S : Finset (α ⊕ ℕ)) :=
  F.filter fun i => Sum.inl i ∈ S ∧ avoid (hit (removes e) (e i)) (S.erase (.inl i))

theorem mem_kept : i ∈ kept F e S ↔ i ∈ F ∧ Sum.inl i ∈ S ∧
    avoid (hit (removes e) (e i)) (S.erase (.inl i)) := by
  classical
  exact mem_filter

theorem kept_sub : kept F e S ⊆ F := fun _ m => (mem_kept.mp m).1

theorem kept_disjoint (F : Finset α) (e : α → Names) (S : Finset (α ⊕ ℕ)) :
    DisjointEdges (kept F e S) e := by
  intro i hi j hj n
  apply disjoint_left.mpr
  intro v vi vj
  have m : Sum.inl j ∈ S.erase (.inl i) :=
    mem_erase.mpr ⟨fun eq => n (Sum.inl.inj eq.symm),(mem_kept.mp hj).2.1⟩
  exact (mem_kept.mp hi).2.2 _ m ⟨v,vi,vj⟩

theorem kept_live {j : α} (mi : i ∈ kept F e S) (mj : j ∈ live F e a q τ L S) :
    Disjoint (e i) (e j) := by
  apply disjoint_left.mpr
  intro v vi vj
  exact (mem_live.mp mj).2.1 _ (mem_kept.mp mi).2.1 ⟨v,vj,vi⟩

theorem Slack.isolated (h : Slack V F e a r q l) (nt : 0 ≤ τ) (pl : 0 < l) (mi : i ∈ F) :
    τ/l * a i * exp (-(r*τ)) ≤
      prob (F.disjSum V) (select (rate F e a τ l)) (fun S => i ∈ kept F e S) := by
  let k := rate F e a τ l
  let Q := hit (removes e) (e i)
  have m : Sum.inl i ∈ F.disjSum V := inl_mem_disjSum.mpr mi
  obtain ⟨v,mv⟩ := (h.rank i mi).1
  have p := alone_prob m k Q ⟨v,mv,mv⟩
  have eq : (fun S => i ∈ kept F e S) =
      (fun S : Finset (α ⊕ ℕ) => Sum.inl i ∈ S ∧ avoid Q (S.erase (.inl i))) := by
    funext S
    simp [mem_kept,mi,Q]
  rw [eq]
  refine le_trans ?_ p
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg nt pl.le) (h.nn i mi))
  rw [exp_le_exp,neg_le_neg_iff]
  exact ((h.rates nt pl).upper (h.sub i mi)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.rank i mi).2) nt)

theorem Slack.survival (h : Slack V F e a r q l) (nt : 0 ≤ τ) (pl : 0 < l) (mi : i ∈ F)
    {b : ℝ} (loss : prob (F.disjSum V) (select (rate F e a τ l)) (bad F e a q τ L i) ≤ b) :
    exp (-((e i).card * τ)) - b ≤
      prob (F.disjSum V) (select (rate F e a τ l)) (fun S => i ∈ live F e a q τ L S) := by
  have rates := h.rates nt pl
  have z := (valid_select rates.nn).except (avoid (hit (removes e) (e i))) (bad F e a q τ L i)
  rw [avoid_prob] at z
  simp only [mem_live,mi,true_and]
  exact (sub_le_sub (exp_le_exp.mpr (neg_le_neg (rates.upper (h.sub i mi)))) loss).trans z
end
end AHC.Matching
