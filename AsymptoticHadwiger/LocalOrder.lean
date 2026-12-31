import AsymptoticHadwiger.LocalAdvance
import AsymptoticHadwiger.LocalSparse

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} {F : SimpleGraph V} {x y z v w u : V} {U W : Set V}
  {m n i j k l r s d t : ℕ} {o : V → ℕ}

variable [Fintype V] {P : Finset V}

theorem Fan.good (h : Fan F (rest o k) x P (s+1)) (b : s ≤ t)
    (links : ∀ j ∈ before F o x k, ∃ v ∈ P, ∃ w, o w = j ∧ F.Adj v w) :
    Good F (advance o k P) k t := by
  have a := preserves o k P
  constructor
  · intro v _
    rw [show {v | advance o k P v = k} = (↑P : Set V) from Set.ext (current h.sub)]
    exact h.connected
  · intro u hu j m
    rw [a.before_eq le_rfl] at m
    obtain ⟨l,y,n,e,q⟩ := mem_before.mp m
    obtain ⟨i,p⟩ := h.paths u ((current h.sub u).mp hu)
    have walk := (p.mono (W := rest o k) (fun _ z => h.sub _ z)).append q
    obtain ⟨v,c,w,d,adj⟩ := links j (mem_before.mpr ⟨l,y,_,e,walk⟩)
    exact ⟨v,(current h.sub v).mpr c,w,(a j l w).mpr d,adj⟩
  · intro v r
    refine le_trans (h.small v r _ ?_ ?_) (Nat.mul_le_mul_right _ (Nat.succ_le_succ b))
    · exact fun w m => (current h.sub w).mp (mem_points.mp m).1
    · intro w m
      rw [← a.rest_eq (i := k) le_rfl]
      exact (mem_points.mp m).2

theorem finish_order (minor : HadAtMost F t)
    (o : V → ℕ) (k : ℕ) (old : ∀ l < k, Good F o l t) :
    ∃ f : V → ℕ, ThinOrder F f (t+1) := by
  classical
  let R (f : V → ℕ) (i : ℕ) := univ.filter fun v => i ≤ f v
  suffices ∀ n, (R o k).card ≤ n → ∃ f : V → ℕ, ThinOrder F f (t+1) from
    this _ le_rfl
  intro n
  induction n generalizing k o with
  | zero =>
    intro small
    have done (v : V) : o v < k := by
      by_contra! a
      exact (Nat.not_le_of_lt (card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,a⟩⟩)) small
    refine ⟨o,fun v i h => bag_bound minor (fun j l => old j (l.trans (h.trans_lt (done v)))),?_⟩
    intro v j r
    by_cases l : j < k
    · exact (old j l).size v r
    have e : points F o v j r = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w m
      exact l ((mem_points.mp m).1.ge.trans_lt (done w))
    simp [e]
  | succ n ih =>
    intro small
    by_cases a : (R o k).Nonempty
    · obtain ⟨x,m⟩ := a
      have l : k ≤ o x := (mem_filter.mp m).2
      obtain ⟨P,h,s⟩ := collect l F (before F o x k) (Subset.refl _)
      have g := h.good (before_bound minor old) s
      have sub : R (advance o k P) (k+1) ⊂ R o k := by
        constructor
        · intro v b
          have le : k+1 ≤ advance o k P v := (mem_filter.mp b).2
          unfold advance at le
          exact mem_filter.mpr ⟨mem_univ _,by split_ifs at le <;> omega⟩
        · intro bad
          have le : k+1 ≤ advance o k P x := (mem_filter.mp (bad m)).2
          rw [(current h.sub x).mpr h.root] at le
          omega
      apply ih (advance o k P) (k+1) _ (Nat.le_of_lt_succ ((card_lt_card sub).trans_le small))
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
      · exact g
      exact (old j lt).preserve (preserves o k P) lt
    exact ih o k old (by simp [not_nonempty_iff_eq_empty.mp a])

theorem thin_order (minor : HadAtMost F t) : ∃ o : V → ℕ, ThinOrder F o (t+1) :=
  finish_order minor (fun _ => 0) 0 (by intro i h; omega)

end
end AHC.Local
