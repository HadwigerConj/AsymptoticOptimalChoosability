import AsymptoticHadwiger.PieceEntrance
import AsymptoticHadwiger.LightNeighbour

namespace AHC.Path
open Finset
noncomputable section
open scoped Classical
variable {ι : Type} {G : SimpleGraph ℕ} {U S T P Q : Finset ℕ}
  {x y z b : ℕ} {L : ι → ℕ → Prop} {h i j : ι}
  {w : ℕ → ℝ} {r : ℝ}

variable {a p u : ℕ} {k : ι}

/-- Here u and b are the vertices denoted by p* and z*. The
representative k supplied by the route lemma misses both of them. -/
theorem Entrance.representative (e : Entrance G U T S L a p h i j)
    (g : Growth G U w L r) (zu : z ∈ U) (zt : reaches G z T) (zs : reaches G z S)
    (jz : ¬L j z) (az : G.Adj z a) (out : a ∉ S)
    (kt : ¬contact L T k) (miss : ¬contact L (insert z S) k)
    (uu : u ∈ U) (ut : reaches G u T) (hu : ¬L h u) (ju : ¬L j u)
    (bu : b ∈ U) (cl : z = b ∨ G.Adj z b) (choose : reaches G b S → z = b)
    (small : L j b → w b ≤ 2*w a) :
    ¬L k u ∧ ¬L k b := by
  obtain ⟨hz,iz⟩ := e.sees_both g zu zt zs jz
  have v := miss
  rw [contact_insert,not_or] at v
  constructor
  · intro ku
    exact g.exclusive e.sub e.core e.sample e.joined zu uu zt ut hz ku hu v.1
      e.ht kt e.hs v.2 e.js e.jt jz ju z (mem_insert_self _ _) zs
  obtain ⟨P,x,l⟩ := leg e.sample zs hz e.hs e.js jz
  have absent : ¬contact L P k := by
    rintro ⟨t,m,f⟩
    exact miss ⟨_,l.sub m,f⟩
  refine l.missed g (l.sub_all e.sub zu) e.left bu az
    (e.separate g _ (mem_insert_self _ _)) out iz e.ia e.is' absent ?_ small
  intro seen
  have ne : z ≠ b := fun eq => v.1 (eq.symm ▸ seen)
  exact ⟨cl.resolve_left ne,fun f => ne (choose f)⟩

end
end AHC.Path
