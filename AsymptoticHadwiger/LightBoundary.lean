import AsymptoticHadwiger.LightContact
import AsymptoticHadwiger.LightDetour
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}

variable {k : ι}

theorem Growth.heavier (g : Growth G U w hit r) (m : x ∈ U) (n : y ∈ U)
    (e : G.Adj x y) (miss : ¬hit i x) (seen : hit i y) : r*w x < w y := by
  have t : {x,y} ⊆ U := insert_subset m (singleton_subset_iff.mpr n)
  have j : Joined G {x,y} := .add (.single y) (mem_singleton_self _) e.symm
  have b := g.grow _ t j i ⟨_,mem_insert_of_mem (mem_singleton_self _),seen⟩ {x}
    (singleton_subset_iff.mpr (mem_insert_self _ _)) (by simp [SimpleGraph.IsIndepSet])
    (by simpa using miss)
  rw [sum_insert (by simpa using e.ne),sum_singleton,sum_singleton] at b
  linarith only [b]

theorem Growth.tall_boundary (g : Growth G U w hit r)
    (m : z ∈ U) (s : O ⊆ U) (high : ∀ x ∈ O, h ≤ w x)
    (touch : z ∈ O ∨ ∃ v ∈ O, G.Adj v z) (miss : ∀ v ∈ O, ¬hit i v)
    (see : hit i z) : h < w z := by
  obtain ⟨x,u,e⟩ := touch.resolve_left (fun k => miss z k see)
  have k := g.heavier (s u) m e (miss _ u) see
  exact (high x u).trans_lt ((lt_mul_of_one_lt_left (g.positive x (s u)) g.factor).trans k)

theorem Growth.boundary_sees (g : Growth G U w hit r)
    (v : V ⊆ U) (s : S ⊆ U) (m : z ∈ U)
    (j : Joined G V) (c : Joined G S) (o : O ⊆ V)
    (aV : a ∈ V) (ha : hit i a) (only : ∀ x ∈ V, hit i x → x = a)
    (miss : ∀ x ∈ S, ¬hit i x) (odd : ∀ x ∈ O, ¬hit i x)
    (out : ∀ x ∈ V, ¬hit k x) (seen : ∃ x ∈ S, hit k x)
    (large : 2*h ≤ w a) (high : ∀ x ∈ O, 2*h ≤ w x) (low : ∀ x ∈ S, w x < h)
    (touch : z ∈ O ∨ ∃ x ∈ O, G.Adj x z) (link : ∃ x ∈ S, G.Adj x z) :
    hit k z := by
  by_contra no
  obtain ⟨x,u,e⟩ := link
  obtain ⟨y,t,f⟩ := seen
  have sub := insert_subset m s
  have con := c.add u e
  by_cases l : hit i z
  · have mark : Marked hit (insert z S) z :=
      ⟨i,l,fun _ k b => (mem_insert.mp k).resolve_right (fun r => miss _ r b)⟩
    obtain ⟨p,q,b,r⟩ := (g.restrict sub).first_contact con (mem_insert_self _ _) mark
      ⟨_,mem_insert_of_mem t,f⟩ no
    have h' := low p ((mem_insert.mp q).resolve_left (fun k => no (k ▸ b)))
    linarith only [h',r,g.tall_boundary m (o.trans v) high touch odd l]
  have join : Joined G (V ∪ insert z S) := by
    rcases touch with p|⟨y,k,e⟩
    · exact j.common con (o p) (mem_insert_self _ _)
    exact j.union_edge con (o k) (mem_insert_self _ _) e
  have mark : Marked hit (V ∪ insert z S) a := by
    refine ⟨i,ha,?_⟩
    intro x k b
    rcases mem_union.mp k with p|p
    · exact only x p b
    exact (miss _ ((mem_insert.mp p).resolve_left (fun t => l (t ▸ b))) b).elim
  obtain ⟨p,q,b,r⟩ := (g.restrict (union_subset v sub)).first_contact join (mem_union_left _ aV)
    mark ⟨_,mem_union_right _ (mem_insert_of_mem t),f⟩ (out _ aV)
  have w := (mem_union.mp q).resolve_left (fun t => out _ t b)
  have h' := low p ((mem_insert.mp w).resolve_left (fun k => no (k ▸ b)))
  linarith only [large,r,h']
end
end AHC.Path
