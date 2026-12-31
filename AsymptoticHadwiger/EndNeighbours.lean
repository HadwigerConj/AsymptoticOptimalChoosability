import AsymptoticHadwiger.ChooseFreeEnd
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

def base (f : ℕ → ℕ) (n : ℕ) := (parity f n 0).erase (f n)

def Near (p : Params) (d : Data) (z : ℝ) (L : ℕ → ℕ → Prop) (C P : Names)
    (f : ℕ → ℕ) (n x : ℕ) :=
  x ∈ C ∧ EndCandidate d p.q (z^120) L P (f n) (f (n-1)) x

variable (r : Frame p d z δ L C D B P κ f n)
include r

theorem last_even : f n ∈ parity f n 0 := by
  have a := r.path
  exact in_parity.mpr ⟨n,le_rfl,even_length
    (a.line.number a.growth a.len a.left a.right).toHyp,rfl⟩

theorem base_sub : base f n ⊆ P.erase (f n) := by
  have ep : parity f n 0 ⊆ P := (parity_sides r.path.line r.path.eq).cover ▸ subset_union_left
  exact fun t m => mem_erase.mpr ⟨(mem_erase.mp m).1,ep (mem_erase.mp m).2⟩

theorem edge (a : Near p d z L C P f n x) : d.G.Adj (f (n-1)) x :=
  (a.2.2.2.2 _ (r.path.odd_inside.1 r.path.penultimate.1)).mpr rfl

theorem off (a : Near p d z L C P f n x) (m : u ∈ base f n) : ¬d.G.Adj u x := by
  intro e
  have h := (a.2.2.2.2 _ (r.base_sub m)).mp e
  exact disjoint_left.mp (parity_sides r.path.line r.path.eq).disjoint
    (h ▸ (mem_erase.mp m).2) r.path.penultimate.1

theorem below (a : Near p d z L C P f n x) (no : ¬CoversAt L P (f n) x) :
    profileLe L x (f n) := by
  obtain ⟨b,o,s,w,t⟩ := a
  have e := r.space.adjacent r.mates b o s w t
  unfold CoversAt at no
  push Not at no
  obtain ⟨j,l,h⟩ := no
  intro i k
  by_contra m
  exact (r.space.growth b s).different_profiles
    (mem_insert_of_mem (r.path.line.inside n le_rfl)) (mem_insert_self _ _)
    l.1 h k m e

theorem lower (a : Near p d z L C P f n x) :
    (∑ t ∈ P, rounded p d t) + rounded p d (f 0) + rounded p d (f n) <
      2*(∑ t ∈ parity f n 0, rounded p d t) + rounded p d x := by
  have l := r.path
  obtain ⟨ends,_,_⟩ := l.line.ends l.eq l.len l.growth l.left l.right
  obtain ⟨i,pr,see⟩ := a.2.2.2.1
  rw [← r.space.setup.rate] at l
  exact l.attachment_lower (r.space.growth a.1 a.2.2.1) a.2.1 pr see (.inr rfl)
    ⟨_,mem_erase.mpr ⟨l.penultimate.2,mem_erase.mpr ⟨ends.other,ends.right.2.1⟩⟩,r.edge a⟩

end Frame
end
end AHC.State.Sample
