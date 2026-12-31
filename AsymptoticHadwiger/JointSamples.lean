import AsymptoticHadwiger.SmallSample
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}

open Real
variable {ι : Type} {L : Finset ι} {W' : ι → Names} {D' : ι → Finset Names}

def Joint (d : Data) (q y : ℝ) (L : Finset ι) (W' : ι → Names)
    (D' : ι → Finset Names) (B : Names) (size : ℝ) : Prop :=
  ∃ S, Sampled d q y (B ∪ S) ∧ Disjoint B S ∧
    ∀ i ∈ L, ∃ P ⊆ S, Meets d (W' i) (D' i) P ∧ P.card ≤ size

theorem Availability.joint (f : Availability d q y a b k)
    (r : ∀ i ∈ L, Region d (W' i) h)
    (large : ∀ i ∈ L, ∀ T ∈ D' i, T ⊆ W' i ∧ h ≤ T.card)
    (rate : 0 < g) (margin : ∀ i ∈ L, (W' i).card * g + b ≤ h)
    (time : ∀ i ∈ L, ((D' i).card + ((W' i).card:ℝ)) * exp (-(n*g)) < 1)
    (init : Ready d q y a 1 B) (space : B.card + L.card*(3*n) ≤ k) (size : ℝ)
    (limit : (3:ℝ)*n ≤ size) : Joint d q y L W' D' B size := by
  classical
  induction L using Finset.induction_on generalizing B with
  | empty =>
    exact ⟨∅,by simpa using init.toSampled,by simp,by simp⟩
  | insert i L ni ih =>
    have m := mem_insert_self i L
    have l := subset_insert i L
    rw [card_insert_of_notMem ni,add_mul,one_mul] at space
    obtain ⟨P,p,small,j,dis⟩ := f.sample (r i m) (large i m) rate
      (margin i m) (time i m) init (by omega)
    have card := card_union_le B P
    obtain ⟨S,s,z,good⟩ := ih (fun x a => r x (l a)) (fun x a => large x (l a))
      (fun x a => margin x (l a)) (fun x a => time x (l a)) j (by omega)
    rw [union_assoc] at s
    refine ⟨P ∪ S,s,disjoint_union_right.mpr ⟨dis,z.mono_left subset_union_left⟩,?_⟩
    intro x mx
    rcases mem_insert.mp mx with rfl|h
    · exact ⟨P,subset_union_left,p,le_trans (by exact_mod_cast small) limit⟩
    obtain ⟨Q,mq,u,v⟩ := good x h
    exact ⟨Q,mq.trans subset_union_right,u,v⟩
end
end AHC.State.Sample
