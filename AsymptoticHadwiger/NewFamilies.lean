import AsymptoticHadwiger.NewProfiles
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}



theorem FirstPath.private_or_tail {r : ℝ} {w : ℕ → ℝ}
    (a : FirstPath d z y L P f n w r) (hit : AHC.Path.contact L P i) :
    PrivateAt L P (f 0) i ∨ AHC.Path.contact L (tailSet P f) i := by
  by_cases h : AHC.Path.contact L (tailSet P f) i
  · exact .inr h
  have old := (a.line.ends a.eq a.len a.growth a.left a.right).2.1
  have only (v) (m : v ∈ P) (l : L i v) : v = f 0 := by
    by_contra e
    have eq : v = f 1 := by_contra fun t =>
      h ⟨_,mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,m⟩⟩,l⟩
    exact h (old.skip i (eq ▸ l))
  obtain ⟨v,m,l⟩ := hit
  exact .inl ⟨only v m l ▸ l,only⟩

theorem no_tail (hit : PrivateAt L P (f 0) i) :
    ¬AHC.Path.contact L (tailSet P f) i := by
  rintro ⟨v,m,t⟩
  obtain ⟨ne,p⟩ := mem_erase.mp (mem_erase.mp m).2
  exact ne (hit.2 v p t)

namespace NewStart
variable {w : ℕ}
variable (b : NewStart d P f n v w)
include b
variable (path : FirstPath d p.q y L P f n (rounded p d) (p.L-1))
include path

omit b in
theorem full (cover : CoversAt L P (f 0) v) :
    ∀ i ∈ d.A, ∃ t ∈ newPath P f v w, L i t := by
  intro i m
  rcases path.private_or_tail (path.full _ m) with h|⟨t,g,h⟩
  · exact ⟨_,mem_insert_self _ _,cover i h⟩
  exact ⟨_,mem_insert_of_mem (mem_insert_of_mem g),h⟩

theorem families
    (new : FirstPath d p.q y L (newPath P f v w) (swapStart f v w) n (rounded p d) (p.L-1))
    (cover : CoversAt L P (f 0) v) (first : profileLe L v (f 0)) :
    ∀ l, PrivateAt L (newPath P f v w) v l ↔ PrivateAt L P (f 0) l := by
  intro l
  constructor
  · intro h
    have t := no_tail (f:=swapStart f v w) h
    rw [b.tail_eq] at t
    exact (path.private_or_tail ⟨_,path.line.inside 0 (Nat.zero_le _),first l h.1⟩).resolve_right t
  intro h
  have t := no_tail (f:=f) h
  rw [← b.tail_eq] at t
  exact (new.private_or_tail ⟨v,mem_insert_self _ _,cover l h⟩).resolve_right t

end NewStart
end
end AHC.State.Sample
