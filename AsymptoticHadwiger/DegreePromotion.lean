import AsymptoticHadwiger.SimultaneousLevels
import AsymptoticHadwiger.MinorDegrees

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι : Type} [Fintype V] {l l' : V → ℕ} {S T : Finset V}
  {j q : ℕ} {x : V} {c M : ℝ}
variable {G : SimpleGraph V} {t w : ℕ} {d : ℝ}

omit [Fintype V] in
theorem degree_mono (G : SimpleGraph V) (sub : S ⊆ T) (x : V) :
    degreeIn G S x ≤ degreeIn G T x :=
  card_le_card (filter_subset_filter _ sub)

def DegreeSupport (G : SimpleGraph V) (w : ℕ) (d : ℝ) (l : V → ℕ)
    (j : ℕ) (S : Finset V) : Prop :=
  ∀ x ∈ S, w ≤ j ∧ x ∈ upper l (j-w) ∧ d ≤ degreeIn G (upper l (j-w)) x

theorem DegreeSupport.mono (h : DegreeSupport G w d l j S) (le : l ≤ l') :
    DegreeSupport G w d l' j S := by
  intro v m
  obtain ⟨z,a,b⟩ := h v m
  exact ⟨z,increase le _ a,b.trans (Nat.cast_le.mpr (degree_mono G (increase le _) v))⟩

def degreeCost (c : ℝ) (w t : ℕ) (d : ℝ) := c^w*(2*limit t/d)

theorem DegreeSupport.bound (h : DegreeSupport G w d l j S)
    (hc : 0 < c) (hd : 0 < d) (minor : HadAtMost G t) (ht : 0 < t)
    (top : ∀ q, mass c l q ≤ M) :
    c^j*S.card ≤ degreeCost c w t d * M := by
  have nn : 0 ≤ M := le_trans (by unfold mass; positivity) (top 0)
  unfold degreeCost
  rcases S.eq_empty_or_nonempty with e|⟨x,m⟩
  · rw [e,card_empty,Nat.cast_zero,mul_zero]
    positivity
  have le := (h x m).1
  have sub : S ⊆ upper l (j-w) := fun y u => (h y u).2.1
  have b := (Represents.identity G _).high minor ht d sub (fun y u => (h y u).2.2)
  have card : (S.card:ℝ) ≤ (2*limit t/d)*(upper l (j-w)).card := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    exact b
  calc
    _ ≤ c^j*((2*limit t/d)*(upper l (j-w)).card) := by gcongr
    _ = c^w*(2*limit t/d)*mass c l (j-w) := by
      unfold mass
      rw [show c^j = c^w*c^(j-w) by rw [← pow_add,Nat.add_sub_of_le le]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (top _) (by positivity)

def degreeRule (w : ℕ) (hc : 0 < c) (hd : 0 < d) (minor : HadAtMost G t)
    (ht : 0 < t) : Rule V c where
  cost := degreeCost c w t d
  valid := DegreeSupport G w d
  done l j := w ≤ j → ∀ v, l v < j → (degreeIn G (upper l (j-w)) v:ℝ) ≤ d
  empty := by simp [DegreeSupport]
  mono le h := h.mono le
  bound _ h := h.bound hc hd minor ht
  step := by
    intro l j S _ valid fail
    push Not at fail
    obtain ⟨le,v,low,big⟩ := fail
    have small : ∀ x ∈ ({v} : Finset V), l x < j := by simpa using low
    have grow := promote_le small
    refine ⟨{v},singleton_nonempty _,small,?_⟩
    intro x m
    rcases mem_union.mp m with e|e
    · exact valid.mono grow x e
    have eq := mem_singleton.mp e
    subst x
    exact ⟨le,nested _ (Nat.sub_le j w) (promoted _ _ _ e),
      big.le.trans (Nat.cast_le.mpr (degree_mono G (increase grow _) _))⟩
end
end AHC.Levels
