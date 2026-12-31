import AsymptoticHadwiger.DenseParts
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


def StrongParts (G : SimpleGraph ℕ) (W : Names) (D : Finset Names) (h g : ℝ) :=
  Parts G W D ∧ ∀ C ∈ D, Dense G C h ∧ ∀ T ⊆ C, (T.card:ℝ) ≤ g → Joined G (C \ T)

theorem Parts.refine (v : Extremal p F U d) (test : TestBounds p y z)
    (f : Availability d p.q y a b k) (na : 0 ≤ a) (ng : 0 ≤ g)
    (cap : ⌊1/p.β⌋₊ + 1 ≤ k) (sub : W ⊆ d.O) (src : Dense d.G W h)
    (bg : b < h/2) (gg : g < h/2) (cost : ((⌊1/p.β⌋₊:ℝ)+1)*g ≤ h/2)
    (rem : n + D.card = ⌊1/p.β⌋₊ + 1) (r : Parts d.G (W \ Z) D)
    (loss : (Z.card:ℝ) ≤ D.card*g) :
    ∃ P : Names, (P.card:ℝ) ≤ ((⌊1/p.β⌋₊:ℝ)+1)*g ∧
    ∃ A : Finset Names, A.card ≤ ⌊1/p.β⌋₊ ∧ StrongParts d.G (W \ P) A (h/2) g := by
  induction n using Nat.strong_induction_on generalizing Z D with
  | h n ih =>
    have small : (Z.card:ℝ) ≤ ((⌊1/p.β⌋₊:ℝ)+1)*g :=
      loss.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show D.card ≤ ⌊1/p.β⌋₊+1 by omega)) ng)
    have den := fun C m => r.dense src (small.trans cost) (C:=C) m
    have wide := fun C m => (den C m).size (r.ne C m)
    have bound := r.limit (sdiff_subset.trans sub) f na v test (fun C m => bg.trans_le (wide C m)) cap
    by_cases ok : ∀ C ∈ D, ∀ T ⊆ C, (T.card:ℝ) ≤ g → Joined d.G (C \ T)
    · exact ⟨Z,small,D,bound,r,fun C m => ⟨den C m,ok C m⟩⟩
    push Not at ok
    obtain ⟨C,m,T,s,l,bad⟩ := ok
    have ne : (C \ T).Nonempty := by
      obtain ⟨x,u,w⟩ := exists_mem_notMem_of_card_lt_card
        (Nat.cast_lt.mp (l.trans_lt (gg.trans_le (wide C m))))
      exact ⟨x,mem_sdiff.mpr ⟨u,w⟩⟩
    obtain ⟨A,u,e⟩ := r.split m s ne bad
    rw [show (W \ Z) \ T = W \ (Z ∪ T) by ext; simp [and_assoc]] at u
    refine ih (n-1) (by omega) (D:=A) (by omega) u ?_
    have c : ((Z ∪ T).card:ℝ) ≤ Z.card + (T.card:ℝ) := by exact_mod_cast card_union_le Z T
    rw [e,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact c.trans (add_le_add loss l)
end
end AHC.State.Sample
