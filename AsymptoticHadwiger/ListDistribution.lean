import AsymptoticHadwiger.ListDemand
namespace AHC.Tokens
open Finset Containers Earlier
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X Y I : Finset V}
  {U C T : Finset (V × ℕ)} {A : Finset (Finset (V × ℕ))}
  {m t : ℕ} {q r : ℝ} {y : V → ℝ} {v : V}

open Real
variable {S : Finset V} {L ξ : ℝ} {W : Finset (V → ℝ)}
variable {η c φ ψ : ℝ} {D : Finset V}

variable [Fintype V]

theorem distribution {d : V → ℝ} (nn : ∀ v, 0 ≤ d v)
    (bound : ∀ y, Test G D m y → ∑ v ∈ D, d v*y v ≤ 1) :
    Distribution G m D d := by
  let R (I : Finset V) := I ⊆ D ∧ G.IsIndepSet ↑I ∧ I.card ≤ m
  have down (I) (h : R I) (J) (sub : J ⊆ I) : R J :=
    ⟨sub.trans h.1,h.2.1.mono sub,(card_le_card sub).trans h.2.2⟩
  have empty : R ∅ := by simp [R,SimpleGraph.IsIndepSet]
  let p (v : V) := if v ∈ D then d v else 0
  have nonneg (v : V) : 0 ≤ p v := by unfold p; split <;> simp [nn]
  have claim : p ∈ attainable R 1 := by
    apply exact_mass zero_lt_one nonneg empty down
    intro y pos test
    simp only [p,ite_mul,zero_mul,sum_ite_mem,univ_inter]
    exact bound y ⟨pos,fun I e g k => test _ ⟨e,g,k⟩⟩
  obtain ⟨μ,n,s,w,b⟩ := claim
  exact ⟨μ,⟨n,s⟩,w,b⟩

theorem Tests.lists {P : V → ℝ} (a : Tests G X S m t L ξ r W) (scale : Scale t η ξ ψ c)
    (hL : 2 ≤ L) (hu : L ≤ 11/5) (hd : 0 < ξ) (tiny : ξ < 1/100000000)
    (size : (X.card:ℝ) ≤ (t:ℝ)^(1+η)) (hm : (t:ℝ)^(2*η) ≤ m) (roots : S.card ≤ t)
    (sub : Y ⊆ X) (sample : Sampled X Y W t ξ ψ) (len : ∀ v ∈ Y,
      (L*allowance G S L t v+100*ξ)*ψ*t ≤ P v) (nn : ∀ v, 0 ≤ P v)
    (inc : D ⊆ Y) :
    Distribution G m D (fun v => (1+10*ξ)/P v) ∧
    ∀ v ∈ Y, (if v ∈ D then (1+10*ξ)/P v else 0) ≤ (t:ℝ)^(-1+c/1000) := by
  have range := allowance_bounds (G:=G) scale.time hL roots
  constructor
  · apply distribution (fun v => div_nonneg (by positivity) (nn v))
    intro y test
    exact demand_sum hd tiny hL hu scale.sample scale.time test.1 range
      (fun v e => len v (inc e)) (a.sum scale hd tiny hu size hm sub sample inc test)
  intro v e
  split
  · apply scale.prob hd
    apply le_trans _ (len v e)
    have mul : 0 ≤ L * allowance G S L t v :=
      mul_nonneg (by linarith only [hL]) (by linarith only [(range v).1])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left mul) scale.sample.le) (Nat.cast_nonneg _)
  positivity
end
end AHC.Tokens
