import AsymptoticHadwiger.CompareLegs

namespace AHC.Path
open Finset
noncomputable section
open scoped Classical
variable {ι : Type} {G : SimpleGraph ℕ} {U S T P Q : Finset ℕ}
  {x y z b : ℕ} {L : ι → ℕ → Prop} {h i j : ι}
  {w : ℕ → ℝ} {r : ℝ}

structure PieceStart (G : SimpleGraph ℕ) (L : ι → ℕ → Prop)
    (U : Finset ℕ) (K : Set ι) (h : ι) (S : Finset ℕ) (z : ℕ) : Prop where
  sub : S ⊆ U
  inside : z ∈ U
  joined : Joined G S
  edge : reaches G z S
  sees : L h z
  avoids : ¬contact L S h
  misses : ∀ i ∈ K, ¬L i z

def included (L : ι → ℕ → Prop) (K : Set ι) (S T : Finset ℕ) :=
  ∀ i ∈ K, contact L S i → contact L T i

variable {K : Set ι}

theorem PieceStart.compare (g : Growth G U w L r)
    (a : PieceStart G L U K h S z) (d : PieceStart G L U K h T b)
    (cl : z = b ∨ G.Adj z b) (dis : Disjoint S T)
    (anti : ∀ l ∈ S, ¬reaches G l T) :
    included L K S T ∨ included L K T S := by
  by_contra! bad
  unfold included at bad
  push Not at bad
  obtain ⟨⟨i,ik,is',it⟩,j,jk,jt,js⟩ := bad
  obtain ⟨P,x,s⟩ := leg a.joined a.edge a.sees a.avoids is' (a.misses _ ik)
  obtain ⟨Q,y,t⟩ := leg d.joined d.edge d.sees d.avoids jt (d.misses _ jk)
  have sp := s.sub_all a.sub a.inside
  have tq := t.sub_all d.sub d.inside
  by_cases e : reaches G z T
  · obtain ⟨B,o,r⟩ := leg d.joined e a.sees d.avoids jt (a.misses _ jk)
    exact Leg.common g s r sp (r.sub_all d.sub a.inside) it js
      (a.misses _ ik) (a.misses _ jk)
  by_cases f : reaches G b S
  · obtain ⟨B,o,r⟩ := leg a.joined f d.sees a.avoids is' (d.misses _ ik)
    exact Leg.common g r t (r.sub_all a.sub d.inside) tq it js
      (d.misses _ ik) (d.misses _ jk)
  exact Leg.different g s t sp tq it js (d.misses _ ik) (a.misses _ jk)
    (cl.resolve_left (fun eq => f (eq ▸ a.edge))) a.avoids d.avoids dis anti e f

end
end AHC.Path
