import AsymptoticHadwiger.SeparateSample

namespace AHC.Path
open Finset
noncomputable section
open scoped Classical
variable {ι : Type} {G : SimpleGraph ℕ} {U S T P Q : Finset ℕ}
  {x y z b : ℕ} {L : ι → ℕ → Prop} {h i j : ι}
  {w : ℕ → ℝ} {r : ℝ}

variable {a p : ℕ}

/-- T is the interior of the minimum path, S a connected sample in a
usable piece. The labels h and i are private at a and p on T+a+p,
and j is the new contact in S. -/
structure Entrance (G : SimpleGraph ℕ) (U T S : Finset ℕ) (L : ι → ℕ → Prop)
    (a p : ℕ) (h i j : ι) : Prop where
  sub : S ⊆ U
  core : T ⊆ U
  sample : Joined G S
  joined : Joined G T
  left : a ∈ U
  right : p ∈ U
  atCore : reaches G a T
  ptCore : reaches G p T
  ha : L h a
  ip : L i p
  hp : ¬L h p
  ia : ¬L i a
  ht : ¬contact L T h
  it : ¬contact L T i
  hs : ¬contact L S h
  is' : ¬contact L S i
  js : contact L S j
  jt : ¬contact L T j
  ja : ¬L j a
  jp : ¬L j p

namespace Entrance
variable (e : Entrance G U T S L a p h i j)
include e

theorem separate (g : Growth G U w L r) :
    ∀ v ∈ insert a (insert p T), ¬reaches G v S :=
  g.exclusive e.sub e.core e.sample e.joined e.left e.right e.atCore e.ptCore
    e.ha e.ip e.hp e.ia e.ht e.it e.hs e.is' e.js e.jt e.ja e.jp

theorem sees_both (g : Growth G U w L r)
    (zu : z ∈ U) (zt : reaches G z T) (zs : reaches G z S) (jz : ¬L j z) :
    L h z ∧ L i z := by
  by_cases hz : L h z
  · by_cases iz : L i z
    · exact ⟨hz,iz⟩
    exact (g.exclusive e.sub e.core e.sample e.joined zu e.right zt e.ptCore
      hz e.ip e.hp iz e.ht e.it e.hs e.is' e.js e.jt jz e.jp
      z (mem_insert_self _ _) zs).elim
  by_cases iz : L i z
  · exact (g.exclusive e.sub e.core e.sample e.joined e.left zu e.atCore zt
      e.ha iz hz e.ia e.ht e.it e.hs e.is' e.js e.jt e.ja jz
      z (mem_insert_of_mem (mem_insert_self _ _)) zs).elim
  have edge {v : ℕ} (t : reaches G v T) : reaches G v (insert z T) := by
    obtain ⟨u,m,l⟩ := t
    exact ⟨u,mem_insert_of_mem m,l⟩
  exact (g.exclusive e.sub (insert_subset zu e.core) e.sample (e.joined.adjoin zt)
    e.left e.right (edge e.atCore) (edge e.ptCore) e.ha e.ip e.hp e.ia
    (by rw [contact_insert]; exact not_or.mpr ⟨hz,e.ht⟩)
    (by rw [contact_insert]; exact not_or.mpr ⟨iz,e.it⟩) e.hs e.is' e.js
    (by rw [contact_insert]; exact not_or.mpr ⟨jz,e.jt⟩) e.ja e.jp
    z (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) zs).elim

end Entrance
end
end AHC.Path
