import AsymptoticHadwiger.Reconnect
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


/-- Rejoin the surviving pieces through T. The selected even vertices of
the old path contribute at most w(a) − r w(b) to the difference of weights. -/
theorem FirstPath.reconnect_bound
    (path : FirstPath d p.q y L P f n (rounded p d) (p.L-1))
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (prof : ProfileRules p d y C L) (tc : T ⊆ C)
    (sample : Sampled d p.q y (P ∪ T)) (dis : Disjoint P T)
    (joined : Joined d.G (insert (f n) T)) (vt : v ∈ T) (az : d.G.Adj (f 0) v)
    (safe : ∀ u ∈ T, u ∉ exceptions d p.q y P)
    (cover : ∀ u ∈ ({f 0,f n} : Names), ∀ i, PrivateAt L P u i → ∃ x ∈ T, L i x)
    (xt : I ⊆ T) (ind : d.G.IsIndepSet ↑I)
    (cross : ∀ u ∈ (parity f n 0).erase (f 0), ∀ x ∈ I, ¬d.G.Adj u x) :
    (p.L-1)*rounded p d (f n) + (1+(p.L-1))*(∑ u ∈ I, rounded p d u) <
      rounded p d (f 0) + ∑ u ∈ T, rounded p d u := by
  let D := path.line.number path.growth path.len path.left path.right
  obtain ⟨l,t,lo,lt,hi,_,_,big,no⟩ := D.interval_in_graph
  change t ≤ n at hi
  let S := (retained n l t).image f
  have sub : S ⊆ P := by
    intro x m
    obtain ⟨u,h,rfl⟩ := mem_image.mp m
    exact path.line.inside _ (in_retained.mp h).1
  have keep (i) (a : i ≤ n) (b : Private (fun j => L j ∘ f) 0 (i+1) i ∨
      Private (fun j => L j ∘ f) i (n+1) i) : f i ∈ S := by
    apply mem_image_of_mem
    refine mem_sdiff.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩,fun m => ?_⟩
    exact b.elim (no i m).1 (no i m).2
  have full := path.reconnected_full prof tc sub keep safe cover
  have conn := path.reconnect lo lt hi joined vt az
  obtain ⟨E,es,ee,h⟩ := retained_weight (w:=rounded p d) (r:=p.L-1)
    path.line lo lt hi (even_length D.toHyp) big
  have e : E ⊆ parity f n 0 := ee.trans (erase_subset _ _)
  have ei := (parity_ind path.line 0).mono (show (↑E : Set ℕ) ⊆ ↑(parity f n 0) from e)
  have b := test.full_factor vld room (sample.mono (union_subset_union sub Subset.rfl))
    conn full (union_subset_union es xt) (independent_across ei ind (fun u m => cross u (ee m)))
  rw [sum_union (dis.mono (es.trans sub) xt),sum_union (dis.mono_left sub)] at b
  linarith only [b,h]
end
end AHC.State.Sample
