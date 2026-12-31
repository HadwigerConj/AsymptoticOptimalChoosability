import AsymptoticHadwiger.Basic

namespace AHC.Local
open Finset
noncomputable section

namespace Layers
variable {B : Finset ℕ} {h : ℕ → ℕ} {i j k : ℕ}

/-- A bag is assigned to a layer for which no entry lies between
the two consecutive cut positions. -/
def Free (B : Finset ℕ) (h : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ j ∈ B, h i ≤ j → h (i+1) ≤ j

theorem exists_free (B : Finset ℕ) (h : ℕ → ℕ) (mono : Monotone h) :
    ∃ i, i ≤ B.card ∧ Free B h i := by
  by_contra! bad
  have chooseEntry : ∀ i ∈ range (B.card+1), ∃ j ∈ B, h i ≤ j ∧ j < h (i+1) := by
    intro i m
    have a := bad i (Nat.le_of_lt_succ (mem_range.mp m))
    unfold Free at a
    push Not at a
    exact a
  choose! f hf lo hi using chooseEntry
  have bound : (range (B.card+1)).card ≤ B.card := by
    apply card_le_card_of_injOn f hf
    intro i mi j mj eq
    change f i = f j at eq
    rcases lt_trichotomy i j with lt|e|lt
    · exact ((hi i mi).not_ge ((mono lt).trans ((lo j mj).trans_eq eq.symm))).elim
    · exact e
    exact ((hi j mj).not_ge ((mono lt).trans ((lo i mi).trans_eq eq))).elim
  simp at bound

/-- Position h i is one past the last bag in any layer below i. -/
def pick (B : Finset ℕ) (h : ℕ → ℕ) : ℕ := by
  classical
  exact if m : Monotone h then (exists_free B h m).choose else 0

theorem pick_spec (B : Finset ℕ) (m : Monotone h) :
    pick B h ≤ B.card ∧ Free B h (pick B h) := by
  rw [pick,dif_pos m]
  exact (exists_free B h m).choose_spec

def cuts (B : ℕ → Finset ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | k+1 => fun i => if pick (B k) (cuts B k) < i then k+1 else cuts B k i

def layer (B : ℕ → Finset ℕ) (k : ℕ) := pick (B k) (cuts B k)

variable {b c : ℕ → Finset ℕ}

theorem next (b : ℕ → Finset ℕ) (i k : ℕ) :
    cuts b (k+1) i = if layer b k < i then k+1 else cuts b k i := by
  rw [cuts,layer]

theorem bound (b : ℕ → Finset ℕ) (i k : ℕ) : cuts b k i ≤ k := by
  induction k with
  | zero => simp [cuts]
  | succ k ih => rw [next]; split <;> omega

theorem ordered (b : ℕ → Finset ℕ) (k : ℕ) : Monotone (cuts b k) := by
  induction k with
  | zero => intro a b _; simp [cuts]
  | succ k ih =>
    intro i j le
    rw [next,next]
    have := ih le
    have := bound b i k
    split_ifs <;> omega

theorem level_le (b : ℕ → Finset ℕ) (k : ℕ) : layer b k ≤ (b k).card :=
  (pick_spec _ (ordered b k)).1

theorem forward (b : ℕ → Finset ℕ) (i : ℕ) : Monotone fun k => cuts b k i := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [next]
  have := bound b i k
  split <;> omega

theorem skip (l : j < k) (a : layer b j = i) (e : layer b k = i)
    {u : ℕ} (m : u ∈ b k) (lo : cuts b k i ≤ u) : j < u := by
  have z : cuts b k (i+1) ≤ u := by
    have f : Free (b k) (cuts b k) i := e ▸ (pick_spec (b k) (ordered b k)).2
    exact f u m lo
  have y := forward b (i+1) (show j+1 ≤ k from l)
  simp only [next,a,lt_add_one,if_true] at y
  exact y.trans z

end Layers

end
end AHC.Local
