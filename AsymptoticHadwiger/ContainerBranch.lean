import AsymptoticHadwiger.ContainerLink
namespace AHC.Containers
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {U E L T I : Finset V} {H A F : Finset (Finset V)}
    {m s k : ℕ} {q τ : ℝ}


/-- The same final family is obtained from any intermediate set of
answers between the recorded vertices and the input independent set. -/
def Solved (H : Finset (Finset V)) (U : Finset V) (m : ℕ) (q τ : ℝ)
    (A : Finset (Finset V)) :=
  ∃ decode : Finset V → Finset (Finset V), ∀ I ⊆ U, avoids H I → avoids A I →
    ∃ S ⊆ I, τ*S.card + 2*m*mass q A ≤ 4*m*q*U.card ∧
      ∀ R, S ⊆ R → R ⊆ I →
        Valid U m (decode R) q τ ∧ avoids (decode R) I ∧
          ∀ E ∈ H, ∃ T ∈ decode R, T ⊆ E

theorem stop (p : Parameters m q τ) (ok : Valid U m A q τ)
    (done : ∀ E ∈ H, ∃ T ∈ A, T ⊆ E) : Solved H U m q τ A := by
  refine ⟨fun _ => A,fun _ _ _ ind => ⟨∅,empty_subset _,?_,fun _ _ _ => ⟨ok,ind,done⟩⟩⟩
  rw [card_empty,Nat.cast_zero,mul_zero,zero_add]
  linarith only [mul_le_mul_of_nonneg_left (ok.total p) (Nat.cast_nonneg (α:=ℝ) m)]

theorem add_edge (p : Parameters m q τ) (ok : Valid U m A q τ)
    (b : Batch U m q τ A {E} E.card) (e : E ∈ H)
    (next : Solved H U m q τ (grow A {E})) : Solved H U m q τ A := by
  obtain ⟨f,r⟩ := next
  refine ⟨f,?_⟩
  intro I sub ind free
  have pass : avoids {E} I := by
    intro T t
    rw [mem_singleton.mp t]
    exact ind _ e
  obtain ⟨S,k,c,d⟩ := r I sub ind (grow_avoids free pass)
  have step : mass q A ≤ mass q (grow A {E}) :=
    (le_add_of_nonneg_right (div_nonneg (mass_nonneg p.pos.le {E}) (by norm_num : 0 ≤ (2:ℝ)))).trans (b.progress ok p)
  exact ⟨S,k,(add_le_add le_rfl (mul_le_mul_of_nonneg_left step (by positivity))).trans c,d⟩

theorem branch (p : Parameters m q τ) (ok : Valid U m A q τ) (ask : Query A q τ s L)
    (yes : Solved H U m q τ (grow A (link A s L)))
    (no : Solved H U m q τ (grow A {L})) : Solved H U m q τ A := by
  obtain ⟨f,r⟩ := yes
  obtain ⟨g,t⟩ := no
  refine ⟨fun R => if L ⊆ R then f R else g R,?_⟩
  intro I sub ind free
  by_cases pass : L ⊆ I
  · obtain ⟨S,k,c,d⟩ := r I sub ind (grow_avoids free (link_avoids free pass))
    refine ⟨S ∪ L,union_subset k pass,?_,?_⟩
    · have nn := p.pos.le.trans p.small
      have len : ((S ∪ L).card:ℝ) ≤ (S.card:ℝ) + L.card := by exact_mod_cast card_union_le S L
      have rank : (L.card:ℝ) ≤ m := Nat.cast_le.mpr (ask.no p ok).rank
      have step : mass q A + τ/2 ≤ mass q (grow A (link A s L)) :=
        (add_le_add le_rfl (div_le_div_of_nonneg_right (ask.gain p).le (by norm_num : (0:ℝ) ≤ 2))).trans
          ((ask.yes p ok).progress ok p)
      linarith only [c,mul_le_mul_of_nonneg_left len nn,mul_le_mul_of_nonneg_left rank nn,
        mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (α:=ℝ) m)]
    intro R m u
    simp only [if_pos (show L ⊆ R from subset_union_right.trans m)]
    exact d R (subset_union_left.trans m) u
  have skip : avoids {L} I := by
    intro T m
    rw [mem_singleton.mp m]
    exact pass
  obtain ⟨S,k,c,d⟩ := t I sub ind (grow_avoids free skip)
  have step : mass q A ≤ mass q (grow A {L}) :=
    (le_add_of_nonneg_right (div_nonneg (mass_nonneg p.pos.le {L}) (by norm_num : 0 ≤ (2:ℝ)))).trans
      ((ask.no p ok).progress ok p)
  refine ⟨S,k,(add_le_add le_rfl (mul_le_mul_of_nonneg_left step (by positivity))).trans c,?_⟩
  intro R m u
  simp only [if_neg (show ¬L ⊆ R from fun b => pass (b.trans u))]
  exact d R m u
end
end AHC.Containers
