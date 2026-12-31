import AsymptoticHadwiger.NoChord
import AsymptoticHadwiger.Additional
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}

variable {J' : Set ℕ} {δ : ℝ} {w : ℕ → ℝ}
variable {H Y : Names} {cost : ℝ}

variable {j u : ℕ}

variable {N K M' : Names} {o : ℝ}


theorem FirstPath.only_first (path : FirstPath d p.q y L P f n (rounded p d) r)
    (mn : MinimumFor d.G L (↑d.A) P x)
    (g : Growth d.G (insert x P) (rounded p d) L r)
    (az : d.G.Adj (f 0) x) (priv : PrivateAt L P (f 0) i) (seen : L i x) :
    (∀ v ∈ (P.erase (f 0)).erase (f 1), ¬d.G.Adj v x) ∧
    (∀ v ∈ (parity f n 0).erase (f 0), ¬d.G.Adj v x) := by
  obtain ⟨ends,a,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have no := a.no_chord mn g ends.diff.symm ends.inner.symm ends.right.1 path.right az priv seen
  refine ⟨no,?_⟩
  intro v m
  obtain ⟨ne,h⟩ := mem_erase.mp m
  obtain ⟨t,b,w,rfl⟩ := in_parity.mp h
  refine no _ (mem_erase.mpr ⟨?_,mem_erase.mpr ⟨ne,path.line.inside t b⟩⟩)
  intro eq
  have := path.line.inj t b 1 path.len eq
  omega

theorem FirstPath.missed_at_start (path : FirstPath d p.q y L P f n (rounded p d) (p.L-1))
    (g : Growth d.G (insert x P) (rounded p d) L (p.L-1))
    (az : d.G.Adj (f 0) x) (out : x ∉ P)
    (off : ∀ v ∈ (parity f n 0).erase (f 0), ¬d.G.Adj v x)
    (priv : PrivateAt L P (f 0) i) (miss : ¬L i x) :
    (p.L-1)*rounded p d x < -excess p d P ((parity f n 0).erase (f 0)) := by
  let I := (parity f n 0).erase (f 0)
  have e := parity_sides path.line path.eq
  have sub : I ⊆ P := (erase_subset _ _).trans (e.cover ▸ subset_union_left)
  have a := path.line.inside 0 (Nat.zero_le _)
  have ind : d.G.IsIndepSet ↑(insert x I) := by
    rw [← singleton_union]
    apply independent_across (by simp [SimpleGraph.IsIndepSet])
      (e.even.mono (show (↑I : Set ℕ) ⊆ ↑(parity f n 0) from erase_subset _ _))
    intro v m u b h
    obtain rfl := mem_singleton.mp m
    exact off u b h.symm
  have test := g.grow _ Subset.rfl (e.joined.add a az) i ⟨_,mem_insert_of_mem a,priv.1⟩ _
    (insert_subset_insert x sub) ind (fun v m b => by
      have k := (mem_insert.mp m).resolve_left fun h => miss (h ▸ b)
      exact (mem_erase.mp k).1 (priv.2 _ (sub k) b))
  rw [sum_insert (fun h => out (sub h)),sum_insert out] at test
  change _ < -excess p d P I
  unfold excess
  linarith only [test]

theorem FirstPath.touches_odd (path : FirstPath d p.q y L P f n (rounded p d) (p.L-1))
    (g : Growth d.G (insert x P) (rounded p d) L (p.L-1))
    (out : x ∉ P) (priv : PrivateAt L P (f 0) i) (seen : L i x)
    (edge : d.G.Adj (f 1) x) :
    excess p d ((P.erase (f 0)).erase (f n)) (parity f n 1) < rounded p d x := by
  obtain ⟨l,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have j := l.left.delete l.joined
  have b := mem_erase.mpr ⟨l.diff.symm,l.right.1⟩
  have m := mem_erase.mpr ⟨l.left.2.2.1.ne.symm,l.left.2.1⟩
  have leaf := l.right.shrink (erase_subset _ _) j b m l.inner.symm
  let T := (P.erase (f 0)).erase (f n)
  have sub : T ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have t : parity f n 1 ⊆ T := by
    intro v h
    obtain ⟨ne,d⟩ := mem_erase.mp (path.odd_inside.1 h)
    exact mem_erase.mpr ⟨ne,mem_erase.mpr ⟨fun e => path.odd_inside.2 (e ▸ h),d⟩⟩
  have test := g.grow _ (insert_subset_insert x sub)
    ((leaf.delete j).add (mem_erase.mpr ⟨l.inner,m⟩) edge) i ⟨x,mem_insert_self _ _,seen⟩ _
    (t.trans (subset_insert _ _)) (parity_ind path.line _)
    (fun v a b => path.odd_inside.2 ((priv.2 v (sub (t a)) b) ▸ a))
  rw [sum_insert (fun h => out (sub h))] at test
  change excess p d T _ < _
  unfold excess
  linarith only [test]
end
end AHC.State.Sample
