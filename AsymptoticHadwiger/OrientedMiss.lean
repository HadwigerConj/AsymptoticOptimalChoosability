import AsymptoticHadwiger.FirstPieces
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
variable {N Z M Y H : Names} {pieces : Finset Names} {σ : ℕ → ℕ}
namespace Frame

structure Selected (p : Params) (d : Data) (z δ : ℝ) (L : ℕ → ℕ → Prop)
    (C D B P : Names) (κ : ℕ → Names) (f : ℕ → ℕ) (n : ℕ) (Z : Names) (pieces : Finset Names)
    (N : Names) (i : ℕ) : Prop where
  frame : Frame p d z δ L C D B P κ f n
  parts : Classes.Pieces p d z L (far d C (parity f n 1)) Z pieces
  pre : PreparedEnd d p.q (z^120) L C P N (f n) pieces ⌈7/δ^2⌉₊
  miss : i ∈ misses d P
  privateEnd : PrivateAt L P (f n) i
  absent : ∀ W ∈ pieces, z^945 ≤ (hood d.G W (f n)).card → ∀ x ∈ W, ¬L i x

theorem orient (r : Frame p d z δ L C D B P κ f n)
    (parts : Classes.Pieces p d z L (far d C (parity f n 1)) Z pieces)
    (endpt : u ∈ ({f 0,f n} : Names))
    (pre : PreparedEnd d p.q (z^120) L C P N u pieces ⌈7/δ^2⌉₊)
    (miss : i ∈ misses d P) (pr : PrivateAt L P u i)
    (off : ∀ W ∈ pieces, z^945 ≤ (hood d.G W u).card → ∀ x ∈ W, ¬L i x) :
    ∃ g, Selected p d z δ L C D B P κ g n Z pieces N i := by
  rcases mem_insert.mp endpt with rfl|h
  · refine ⟨reversePath f n,r.reverse,?_,?_,miss,?_,?_⟩
    · rwa [r.odds]
    · simpa only [reversePath,Nat.sub_self] using pre
    · simpa only [reversePath,Nat.sub_self] using pr
    simpa only [reversePath,Nat.sub_self] using off
  obtain rfl := mem_singleton.mp h
  exact ⟨f,r,parts,pre,miss,pr,off⟩

end Frame
end
end AHC.State.Sample
