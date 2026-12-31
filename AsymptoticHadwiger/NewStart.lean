import AsymptoticHadwiger.PairMoved
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {w : ℕ}
def swapStart (f : ℕ → ℕ) (v w : ℕ) : ℕ → ℕ
  | 0 => v
  | 1 => w
  | k+2 => f (k+2)

def tailSet (P : Names) (f : ℕ → ℕ) := (P.erase (f 0)).erase (f 1)

def newPath (P : Names) (f : ℕ → ℕ) (v w : ℕ) := insert v (insert w (tailSet P f))

theorem keep (k : 2 ≤ i) : swapStart f v w i = f i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le k
  rw [add_comm]
  rfl

structure NewStart (d : Data) (P : Names) (f : ℕ → ℕ) (n v w : ℕ) : Prop where
  old : Line d.G P f n
  eq : vertices f n = P
  len : 2 ≤ n
  left : v ∉ P
  next : w ∉ P
  edge : d.G.Adj v w
  first : ∀ k, 2 ≤ k → k ≤ n → ¬d.G.Adj v (f k)
  second : ∀ k, 2 ≤ k → k ≤ n → (d.G.Adj w (f k) ↔ k = 2)

namespace NewStart
variable (b : NewStart d P f n v w)
include b

theorem tail (hi : 2 ≤ i) (hn : i ≤ n) : f i ∈ tailSet P f :=
  mem_erase.mpr ⟨fun e => (by omega : i ≠ 1) (b.old.inj _ hn _ (by omega) e),
    mem_erase.mpr ⟨fun e => (by omega : i ≠ 0) (b.old.inj _ hn _ (by omega) e),b.old.inside i hn⟩⟩

theorem index (m : u ∈ tailSet P f) : ∃ i, 2 ≤ i ∧ i ≤ n ∧ f i = u := by
  obtain ⟨one,h⟩ := mem_erase.mp m
  obtain ⟨zero,k⟩ := mem_erase.mp h
  rw [← b.eq] at k
  obtain ⟨i,t,rfl⟩ := mem_vertices.mp k
  have j : i ≠ 0 := fun e => zero (congrArg f e)
  have l : i ≠ 1 := fun e => one (congrArg f e)
  exact ⟨i,by omega,t,rfl⟩

theorem path_eq : vertices (swapStart f v w) n = newPath P f v w := by
  have n2 := b.len
  ext u
  rw [mem_vertices,newPath,mem_insert,mem_insert]
  constructor
  · rintro ⟨i,t,rfl⟩
    match i with
    | 0 => exact .inl rfl
    | 1 => exact .inr (.inl rfl)
    | i+2 => exact .inr (.inr (b.tail (by omega) t))
  rintro (rfl|rfl|h)
  · exact ⟨0,by omega,rfl⟩
  · exact ⟨1,by omega,rfl⟩
  obtain ⟨i,k,t,rfl⟩ := b.index h
  exact ⟨i,t,keep k⟩

end NewStart
end
end AHC.State.Sample
