import AsymptoticHadwiger.FamilySize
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
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}

variable {J' : Set ℕ} {δ : ℝ} {w : ℕ → ℝ}
variable {H Y : Names} {cost : ℝ}

variable {j u : ℕ}

variable {N K M' : Names} {o : ℝ}

variable {H₀ l₀ m₀ ω : ℝ} {I₀ I₁ I₂ : Names}

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s


theorem fixed_tests (test : TestBounds p y z) (vld : Extremal p F U d) :
    ∀ K ∈ ({I₀.erase (f 0),I₁.erase (f 0),insert i I₂} : Finset Names),
      K ⊆ d.live ∧ Pass p.q p.θ d.E K ∧ K.card ≤ S.card+1 := by
  have plain (I : Names) (m : I ⊆ S) (ind : d.G.IsIndepSet ↑I) :
      I.erase (f 0) ⊆ d.live ∧ Pass p.q p.θ d.E (I.erase (f 0)) ∧
        (I.erase (f 0)).card ≤ S.card+1 := by
    have sam := s.sampled.mono m
    have row := test.row sam ind (by linarith only [test.card vld sam ind,test.limit]) vld.toValid
    exact ⟨(erase_subset _ _).trans row.sub,row.pass.mono (erase_subset _ _),
      (card_le_card ((erase_subset _ _).trans m)).trans (Nat.le_succ _)⟩
  intro K m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact plain _ (s.first.trans (erase_subset _ _)) s.ind0
  · exact plain _ (s.second.trans (erase_subset _ _)) s.ind1
  have sub := s.odd.trans ((erase_subset _ _).trans (erase_subset _ _))
  have row := test.label_row vld (s.sampled.mono sub) s.ind2 (s.setup.pat.active s.chosen)
    s.fixed_miss (fun _ m => s.setup.safe _ s.chosen _ (s.inside (sub m)))
  exact ⟨row.sub,row.pass,(card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card sub) 1)⟩
end Designations

def substitutes (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop) (C S : Names) (a : ℕ) :=
  C.filter (Substitute p d y L C S a)

def SubstituteConclusions (U : Names) (p : Params) (d : Data) (y z : ℝ) (L : ℕ → ℕ → Prop)
    (C P W S : Names) (f : ℕ → ℕ) (n : ℕ) (g : ℝ) :=
  let V := substitutes p d y L C S (f 0)
  (∀ v, Additional p d y C S v → d.G.Adj (f 0) v →
    (∃ k, PrivateAt L P (f 0) k ∧ (∀ t ∈ W, ¬L k t) ∧ L k v) →
    ∀ t ∈ (parity f n 0).erase (f 0) ∪ W, ¬d.G.Adj t v) ∧
  (∀ v ∈ V, (∀ k, PrivateAt L P (f 0) k → L k v) ∧ g < rounded p d v) ∧
  (∀ x ∈ V, ∀ v ∈ V, x ≠ v → Sampled d p.q y (insert x (insert v S)) → d.G.Adj x v) ∧
  (∀ x ∈ V, ((nonadj d.G V x).card:ℝ) ≤ z^300) ∧
  ∀ T ⊆ V, ∀ I ⊆ d.A, (∀ x ∈ T, ∀ i ∈ I, L i x) →
    ((I.card:ℝ) + T.card/2 ≤ p.t + z^950 ∧
      ∃ B : Boundary, B.Paired d ∧ B.I = I ∧ B.paired ⊆ T ∧
        ((T \ B.paired).card:ℝ) < z^950) ∧
    ∃ R K, Admissible p U R ∧ AHC.State.cost p.q R < z^50 ∧ K ⊆ T ∧
      ((T \ K).card:ℝ) < z^50 ∧ Isolated p d K I R
end
end AHC.State.Sample
