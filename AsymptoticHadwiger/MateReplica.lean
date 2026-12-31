import AsymptoticHadwiger.QuietMates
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
variable (r : Frame p d z δ L C D B P κ f n)
include r

def changeEnd (a v x : ℕ) := if x = a then v else x

theorem attach_mate (ad : Additional p d (z^120) C P v)
    (k : κ v = κ (f 0)) (e : d.G.Adj (f 0) v)
    (hit : ∃ u ∈ parity f n 1, d.G.Adj u v) :
    ∀ t ∈ P.erase (f 0), d.G.Adj t v ↔ d.G.Adj t (f 0) := by
  have a := r.space.setup
  have l := r.path
  rw [← a.rate] at l
  have leaf := (l.line.ends l.eq l.len l.growth l.left l.right).1.left
  obtain ⟨i,h,only⟩ := l.left
  have j := (r.dom.ix.restrict r.dom.sub).same v ad.inside _ (a.sub leaf.1) k
  have no := (l.only_first (a.minimum _ ad.inside ad.sample)
    (r.space.growth ad.inside ad.sample) e ⟨h,only⟩ ((j.2 i).mpr h)).1
  have unique (t) (m : t ∈ P.erase (f 0)) (b : d.G.Adj t v) : t = f 1 :=
    by_contra fun n => no _ (mem_erase.mpr ⟨n,m⟩) b
  obtain ⟨u,m,b⟩ := hit
  have up : u ∈ P.erase (f 0) := mem_erase.mpr
    ⟨fun q => l.odd_inside.2 (q ▸ m),(mem_erase.mp (l.odd_inside.1 m)).2⟩
  intro t w
  constructor
  · intro h
    rw [unique _ w h]
    exact leaf.2.2.1.symm
  intro h
  rw [leaf.2.2.2 _ (mem_erase.mp w).2 h.symm,← unique u up b]
  exact b

theorem mate_replica (ad : Additional p d (z^120) C P v)
    (k : κ v = κ (f 0)) (e : d.G.Adj (f 0) v)
    (hit : ∃ u ∈ parity f n 1, d.G.Adj u v) :
    Replica p d L P (changeEnd (f 0) v) := by
  have a := r.attach_mate ad k e hit
  have ac := r.space.setup.sub (r.path.line.inside 0 (Nat.zero_le _))
  have data := (r.dom.ix.restrict r.dom.sub).same v ad.inside _ ac k
  have ne (t) (m : t ∈ P) : v ≠ t := fun eq => ad.out (eq.symm ▸ m)
  constructor
  · intro x m y l eq
    by_cases h : x = f 0 <;> by_cases b : y = f 0 <;>
      simp [changeEnd,h,b,ne y l,(ne x m).symm] at eq ⊢
    exact eq
  · intro x m y l
    by_cases h : x = f 0 <;> by_cases b : y = f 0 <;> simp only [changeEnd,h,b,if_true,if_false]
    · simp
    · have j := a y (mem_erase.mpr ⟨b,l⟩)
      exact ⟨fun t => (j.mp t.symm).symm,fun t => (j.mpr t.symm).symm⟩
    · exact a x (mem_erase.mpr ⟨h,m⟩)
  · intro x m
    by_cases h : x = f 0
    · simpa only [changeEnd,h,if_true] using data.1
    simp [changeEnd,h]
  intro x m i
  by_cases h : x = f 0
  · simpa only [changeEnd,h,if_true] using data.2 i
  simp [changeEnd,h]

end Frame
end
end AHC.State.Sample
