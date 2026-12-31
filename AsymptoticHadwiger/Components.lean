import AsymptoticHadwiger.AnchorInduction

namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {U S T : Finset ℕ} {a : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ}

/-- Maximum weight of an independent vertex set. -/
theorem maximum_exists (G : SimpleGraph ℕ) (w : ℕ → ℝ) (S : Finset ℕ) :
    ∃ I ⊆ S, G.IsIndepSet ↑I ∧
      ∀ J ⊆ S, G.IsIndepSet ↑J → (∑ v ∈ J, w v) ≤ ∑ v ∈ I, w v := by
  classical
  let F := S.powerset.filter fun I : Finset ℕ => G.IsIndepSet ↑I
  have mem (I : Finset ℕ) : I ∈ F ↔ I ⊆ S ∧ G.IsIndepSet ↑I := by simp [F]
  obtain ⟨I,m,b⟩ := exists_max_image F (fun I => ∑ v ∈ I, w v)
    ⟨∅,(mem _).mpr ⟨empty_subset _,by simp [SimpleGraph.IsIndepSet]⟩⟩
  exact ⟨I,((mem _).mp m).1,((mem _).mp m).2,fun _ s i => b _ ((mem _).mpr ⟨s,i⟩)⟩

def alpha (G : SimpleGraph ℕ) (w : ℕ → ℝ) (S : Finset ℕ) :=
  ∑ v ∈ (maximum_exists G w S).choose, w v

theorem alpha_ge (sub : T ⊆ S) (ind : G.IsIndepSet ↑T) : (∑ v ∈ T, w v) ≤ alpha G w S :=
  (maximum_exists G w S).choose_spec.2.2 T sub ind

def away (G : SimpleGraph ℕ) (a : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter (fun v => ¬ G.Adj a v)

theorem away_sub (sub : T ⊆ S) (av : ∀ v ∈ T, ¬ G.Adj a v) : T ⊆ away G a S := by
  classical
  exact fun v hv => mem_filter.mpr ⟨sub hv,av v hv⟩

theorem AnchorBound.estimates (b : AnchorBound G T a w) (hr : 1 < r) :
    ∃ z ∈ T, G.Adj a z ∧
      (∑ v ∈ T, w v) ≤ alpha G w (away G a T) + alpha G w T ∧
      (∑ v ∈ T, w v) - 2 * alpha G w (away G a T) ≤ w z ∧
      (∑ v ∈ T, w v) - (1+r) * alpha G w (away G a T) ≤ w z := by
  obtain ⟨⟨X,x,Y,y,ix,iy,av,pair⟩,z,hz,adj,Z,s,iz,az,bd⟩ := b
  have nn : 0 ≤ alpha G w (away G a T) := by
    simpa using alpha_ge (w := w) (G := G) (empty_subset (away G a T))
      (by simp [SimpleGraph.IsIndepSet])
  have two := alpha_ge (w := w) (away_sub s az) iz
  refine ⟨z,hz,adj,pair.trans (add_le_add (alpha_ge (away_sub x av) ix) (alpha_ge y iy)),?_,?_⟩
  · linarith
  · nlinarith

theorem rooted_of_minimal (out : a ∉ U) (sub : T ⊆ U) (j : Joined G (insert a T))
    {F : Set ι} (m : Meets hit F T)
    (minimal : ∀ Y ⊂ T, Joined G (insert a Y) → ¬Meets hit F Y) :
    Rooted G T a hit := by
  refine ⟨fun h => out (sub h),j,?_⟩
  intro v hv conn
  have bad := minimal _ (erase_ssubset hv) conn
  unfold Meets at bad
  push Not at bad
  obtain ⟨i,hi,miss⟩ := bad
  have unique (x) (hx : x ∈ T) (p : hit i x) : x = v :=
    by_contra fun ne => miss x (mem_erase.mpr ⟨ne,hx⟩) p
  obtain ⟨x,hx,p⟩ := m i hi
  exact ⟨i,unique x hx p ▸ p,unique⟩

/-- Lemma 11. S is a component of the chosen set T. It is connected and
has no edges to the rest of T. The second bound holds even with coefficient 2. -/
theorem Growth.components (h : Growth G U w hit r) (out : a ∉ U) (sub : T ⊆ U)
    (j : Joined G (insert a T)) {F : Set ι} (m : Meets hit F T)
    (minimal : ∀ Y ⊂ T, Joined G (insert a Y) → ¬Meets hit F Y)
    (cl : ClosedPart G T S) (js : Joined G S) :
    ∃ z ∈ S, G.Adj a z ∧
      (∑ v ∈ S, w v) ≤ alpha G w (away G a S) + alpha G w S ∧
      (∑ v ∈ S, w v) - 2 * alpha G w (away G a S) ≤ w z ∧
      (∑ v ∈ S, w v) - (1+r) * alpha G w (away G a S) ≤ w z := by
  have rooted := (rooted_of_minimal out sub j m minimal).part cl
  exact ((rooted.induction_bound (h.restrict (cl.1.trans sub))).2 js).estimates h.factor

end
end AHC.Path
