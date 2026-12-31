import AsymptoticHadwiger.LocalParts

namespace AHC.Local
open Finset Coin
open scoped ENat
noncomputable section

variable {V : Type} {F : SimpleGraph V} {x y z v w u : V} {U W : Set V}
  {m n i j k l r s d t : ℕ} {o : V → ℕ}

/-- A walk of length n. All vertices except possibly the last lie in U. -/
inductive Steps (F : SimpleGraph V) (U : Set V) : ℕ → V → V → Prop
  | nil {v : V} : Steps F U 0 v v
  | cons {v w u : V} {n : ℕ} : v ∈ U → F.Adj v w → Steps F U n w u → Steps F U (n+1) v u

theorem Close.mono (h : Close F r v w) (le : r ≤ d) : Close F d v w :=
  le_trans h (by exact_mod_cast le)

theorem edge (h : F.Adj v w) : Close F 1 v w := by
  simp only [Close,Nat.cast_one,SimpleGraph.edist_eq_one_iff_adj.mpr h,le_refl]

namespace Steps

theorem start (p : Steps F U m v w) (h : w ∈ U) : v ∈ U := by
  cases p with
  | nil => exact h
  | cons a _ _ => exact a

theorem mono (p : Steps F U m v w) (le : U ⊆ W) : Steps F W m v w := by
  induction p with
  | nil => exact nil
  | cons a e _ ih => exact cons (le a) e ih

theorem close (p : Steps F U m v w) : Close F m v w := by
  induction p with
  | nil => exact self
  | cons a e _ ih => exact ((edge e).add ih).mono (by omega)

theorem append (p : Steps F U m v w) (q : Steps F U n w u) : Steps F U (m+n) v u := by
  induction p with
  | nil => simpa using q
  | cons a e _ ih =>
    rw [Nat.succ_add]
    exact cons a e (ih q)

theorem reverse (p : Steps F U m v w) (h : w ∈ U) : Steps F U m w v := by
  induction p with
  | nil => exact nil
  | cons a e q ih => exact (ih h).append (cons (q.start h) e.symm nil)

theorem inside (p : Steps F U m v w) (h : ∀ z, Close F m v z → z ∈ W) :
    Steps F W m v w := by
  induction p with
  | nil => exact nil
  | cons a e _ ih =>
    exact cons (h _ self) e (ih fun z hz => h z (((edge e).add hz).mono (by omega)))

theorem walk (p : F.Walk v w) : Steps F Set.univ p.length v w := by
  induction p with
  | nil => exact nil
  | cons e _ ih => exact cons (Set.mem_univ _) e ih

end Steps

theorem Close.steps (h : Close F r v w) (s : ∀ z, Close F r v z → z ∈ U) :
    ∃ m ≤ r, Steps F U m v w := by
  have a : F.edist v w ≠ ⊤ := ne_of_lt (lt_of_le_of_lt h (ENat.coe_lt_top _))
  obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top a
  have b : p.length ≤ r := by
    have c : (p.length : ℕ∞) ≤ (r : ℕ∞) := hp.le.trans h
    exact_mod_cast c
  exact ⟨p.length,b,(Steps.walk p).inside fun z hz => s z (hz.mono b)⟩

end
end AHC.Local
