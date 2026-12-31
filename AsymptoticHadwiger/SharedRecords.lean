import AsymptoticHadwiger.RecordDifference
namespace AHC.Records
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {A B S U T : Finset V} {v : V} {k t n b l : ℕ}
  {σ γ C d ρ : ℝ}
variable [DecidableEq V] {M : Finset (Finset V)} {G : SimpleGraph V} {rank : V → ℕ}
variable {h : ℕ}


structure Data (V : Type) (n : ℕ) where
  U : Finset V
  rank : V → ℕ
  last : SimpleGraph V
  S : Fin n → Finset V
  M : Fin n → Finset (Finset V)
  graph : Fin n → SimpleGraph V

namespace Data
variable (a : Data V n)
def later (v : V) := next a.last a.rank a.U v
def prior (j : Fin n) :=
  univ.filter fun i => i < j ∧ ∃ E ∈ a.M j, E ⊆ a.S i
def other (j : Fin n) := outside (a.graph j) a.U (a.S j) (a.M j)

structure Valid (k t b h : ℕ) (d : ℝ) : Prop where
  order : Set.InjOn a.rank ↑a.U
  out : ∀ v ∈ a.U, ((a.later v).card:ℝ) ≤ d
  sub : ∀ i, a.S i ⊆ a.U
  size : ∀ i, (a.S i).card ≤ 2*t
  pieces : ∀ i, Pieces (a.M i) (a.S i) k
  dense : ∀ i, ∀ v ∈ a.S i, (missing a.last (a.S i) v).card ≤ h
  still : ∀ i j, i ≤ j → ∀ v ∈ a.S i, (missing (a.graph j) (a.S i) v).card ≤ h
  few : ∀ j, (a.prior j).card + (a.other j).card + 8*b < (a.M j).card

def starts (b : ℕ) (i : Fin n) := pivots a.last a.rank a.U (a.S i) b

def uses (b : ℕ) (v : V) (f : Fin l → V) (i : Fin n) :=
  v ∈ a.starts b i ∧ Good (a.graph i) a.U (a.S i) (a.later v) (a.M i) b f

def encode (b : ℕ) (i : Fin n) := (a.S i).card / b

structure Ready (k b h l : ℕ) (d : ℝ) : Prop where
  pos : 0 < b
  rank : 2 ≤ k
  near : h ≤ b
  slack : l*(1+h) ≤ b
  small : d*factor k^l ≤ (b:ℝ)/2

variable {a} {i j : Fin n} {f : Fin l → V}

theorem Valid.length (ok : a.Valid k t b h d) (i : Fin n) : (a.M i).card ≤ (a.S i).card :=
  (ok.pieces i).size.1.trans (card_le_card (ok.pieces i).inside)

theorem Valid.starts_many (ok : a.Valid k t b h d) (r : Ready k b h l d) (i : Fin n) :
    b ≤ (a.starts b i).card := by
  have many := ok.few i
  have len := ok.length i
  exact many_pivots (ok.sub i) ok.order (by omega) (fun v m => (ok.dense i v m).trans r.near)

theorem Valid.word_count (ok : a.Valid k t b h d) (r : Ready k b h l d)
    (i : Fin n) (m : v ∈ a.starts b i) :
    (b:ℝ)^l/2 ≤ count (tuples (a.later v) l) (fun f => a.uses b v f i) := by
  have many := ok.few i
  have e := ok.sub i (mem_filter.mp m).1
  have few : (a.S i \ a.later v).card ≤ 2*b := (mem_filter.mp m).2
  have sub : a.later v ⊆ a.U := filter_subset _ _
  have bound := (ok.pieces i).many_good r.rank few (by omega) sub r.pos
    ((mul_le_mul_of_nonneg_right (ok.out v e) (pow_nonneg (factor_range r.rank).1.le _)).trans
      r.small) (a.graph i)
  simpa only [uses,m,true_and] using bound

theorem Valid.shared (ok : a.Valid k t b h d) (r : Ready k b h l d)
    (early : i < j) (same : a.encode b i = a.encode b j)
    (one : a.uses b v f i) (two : a.uses b v f j) : i ∈ a.prior j := by
  have near : (a.S i \ a.later v).card ≤ 2*b := (mem_filter.mp one.1).2
  have diff : (a.S i \ a.S j).card ≤ (a.other j).card + 4*b :=
    two.2.difference one.2.1 near (ok.still i j early.le) r.slack
  have gap : (a.S j).card ≤ (a.S i).card + b := by
    have low := Nat.div_mul_le_self (a.S i).card b
    unfold encode at same
    rw [same] at low
    have high := Nat.mod_add_div (a.S j).card b
    rw [mul_comm b] at high
    have rem := Nat.mod_lt (a.S j).card r.pos
    omega
  have u := card_sdiff_add_card_inter (a.S i) (a.S j)
  have z := card_sdiff_add_card_inter (a.S j) (a.S i)
  rw [inter_comm] at z
  have many := ok.few j
  exact mem_filter.mpr ⟨mem_univ _,early,(ok.pieces j).hit (A:=a.S i) (by omega)⟩
end Data
end
end AHC.Records
