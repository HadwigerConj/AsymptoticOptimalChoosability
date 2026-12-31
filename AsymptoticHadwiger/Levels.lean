import AsymptoticHadwiger.ChooseLevels

namespace AHC.Levels
open Finset Filter Real
noncomputable section
open scoped Classical
variable {V ι : Type} {t w k D j : ℕ} {a b d γ ξ C ε : ℝ}
variable [Fintype V] {G : SimpleGraph V} {p : Scales ι} {l : V → ℕ}

def band (l : V → ℕ) (q w : ℕ) := univ.filter fun x => q ≤ l x ∧ l x < q + w

def Window (G : SimpleGraph V) (l : V → ℕ) (w : ℕ) (d : ℝ) :=
  ∀ q, ∀ v ∈ band l q w, (degreeIn G (band l q w) v:ℝ) ≤ d

theorem window_of_done {c : ℝ} (hc : 0 < c) (hd : 0 < d) (minor : HadAtMost G t)
    (ht : 0 < t) (ok : ∀ j, 0 < j → (degreeRule w hc hd minor ht).done l j) :
    Window G l w d := by
  intro q v m
  have sub : band l q w ⊆ upper l q :=
    fun _ e => mem_upper.mpr (mem_filter.mp e).2.1
  have low := (mem_filter.mp m).2.2
  have z : (degreeIn G (upper l (q+w-w)) v:ℝ) ≤ d :=
    ok (q+w) (Nat.zero_le _ |>.trans_lt low) (Nat.le_add_left w q) v low
  rw [Nat.add_sub_cancel] at z
  exact (Nat.cast_le.mpr (degree_mono G sub _)).trans z

/-- The common minor is chosen before the connected set X. -/
def EarlierSets (G : SimpleGraph V) (l : V → ℕ) (q h k t : ℕ) (γ ξ : ℝ) :=
  ∃ J : SimpleGraph V, Nonempty (Retained G J (upper l (q+1)) (upper l (q+1+h))) ∧
    ∀ X : Finset V, (∀ x ∈ X, l x ≤ q) → (G.induce (X:Set V)).Connected →
      (X.card:ℝ) ≤ (t:ℝ)^γ →
      let S := front G X (upper l (q+1+h))
      (S.card:ℝ) ≤ (1+ξ)*t ∧ Dense J S t γ ∧ Earlier.Common J S ∅ k ξ t

theorem earlier_of_done {q h : ℕ} (cap : ξ ≤ 1)
    (size : Sized G ((t:ℝ)^γ) ξ t (upper l (q+1)) (upper l (q+1+h)))
    (prot : Protected G k t γ ξ (upper l (q+1)) (upper l (q+1+h))) :
    EarlierSets G l q h k t γ ξ := by
  obtain ⟨J,ret,ok⟩ := prot
  refine ⟨J,ret,?_⟩
  intro X levels con small S
  have out : Disjoint X (upper l (q+1)) := disjoint_left.mpr fun x e u =>
    (levels x e).not_gt (mem_upper.mp u)
  have n := size X out con small
  have num : (S.card:ℝ) ≤ 2*t :=
    n.trans (mul_le_mul_of_nonneg_right (by linarith only [cap]) (Nat.cast_nonneg _))
  exact ⟨n,ok X out con small (by exact_mod_cast num)⟩

structure Levelled (p : Scales ι) (G : SimpleGraph V) (l : V → ℕ) (t : ℕ) : Prop where
  short : ∀ i, Window G l (p.w i) (p.localDegree t i)
  long : Window G l (2*p.D+1) (p.longDegree t)
  single : ∀ x, (degreeIn G (upper l (l x+2)) x:ℝ) ≤ (1+p.ξ)*t
  sets : ∀ i q, EarlierSets G l q (p.h i) p.k t (p.γ i) p.ξ

theorem Scales.Ready.levelled [Fintype ι] (h : p.Ready t (allowance ι))
    (minor : HadAtMost G t) :
    ∃ l, Levelled p G l t := by
  obtain ⟨l,ok⟩ := h.choose minor
  have ht := h.ht
  refine ⟨l,?_,?_,?_,?_⟩
  · intro i
    exact window_of_done h.positive (by unfold Scales.localDegree; positivity) minor ht
      (ok (.inr (.inr (.inl i))))
  · exact window_of_done h.positive (by unfold Scales.longDegree; positivity) minor ht
      (ok (.inl ()))
  · exact single_bound (ok (.inr (.inl ())))
  intro i q
  exact earlier_of_done p.cap
    (ok (.inr (.inr (.inr (.inl i)))) (q+1) (Nat.succ_pos _))
    (ok (.inr (.inr (.inr (.inr i)))) (q+1) (Nat.succ_pos _))

/-- Lemma 26 for any fixed finite family of scales with positive
exponent gaps. The threshold is uniform over the order of G. -/
theorem levels [Fintype ι] (p : Scales ι) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [Fintype V] (G : SimpleGraph V), HadAtMost G t →
      ∃ l, Levelled p G l t := by
  filter_upwards [p.ready (show 0 < allowance ι by unfold allowance; positivity)] with t ready
  intro V _ G minor
  exact ready.levelled minor
end
end AHC.Levels
