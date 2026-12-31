import AsymptoticHadwiger.ContainerBranch
namespace AHC.Containers
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {U E L T I : Finset V} {H A F : Finset (Finset V)}
    {m s k : ℕ} {q τ : ℝ}


/-- A failing family of largest mass could be enlarged on every
answer to a query, or by inserting an uncovered edge. -/
theorem solve (p : Parameters m q τ)
    (edges : ∀ E ∈ H, E ⊆ U ∧ E.Nonempty ∧ E.card ≤ m)
    (initial : Valid U m A q τ) : Solved H U m q τ A := by
  by_contra fail
  let D := U.powerset.powerset.filter fun B => Valid U m B q τ ∧ ¬Solved H U m q τ B
  have mem (B) (v : Valid U m B q τ) (b : ¬Solved H U m q τ B) : B ∈ D :=
    mem_filter.mpr ⟨mem_powerset.mpr fun E h => mem_powerset.mpr (v.edges E h).1,v,b⟩
  obtain ⟨B,k,max⟩ := exists_max_image D (mass q) ⟨A,mem _ initial fail⟩
  obtain ⟨ok,bad⟩ := (mem_filter.mp k).2
  have next {F : Finset (Finset V)} {l : ℕ} (b : Batch U m q τ B F l)
      (pos : 0 < mass q F) : Solved H U m q τ (grow B F) := by
    by_contra no
    have large := max _ (mem _ (b.valid ok p) no)
    linarith only [large,b.progress ok p,pos]
  have pos (E : Finset V) : 0 < mass q {E} := by
    simp only [mass,sum_singleton]
    exact pow_pos p.pos _
  by_cases heavy : ∃ s L, Heavy B q τ s L
  · obtain ⟨s,L,ask⟩ := query p ok heavy
    exact bad (branch p ok ask (next (ask.yes p ok) ((p.pos.trans_le p.small).trans (ask.gain p)))
      (next (ask.no p ok) (pos L)))
  apply bad
  apply stop p ok
  intro E h
  by_contra! no
  obtain ⟨sub,ne,sz⟩ := edges E h
  have b := singleton_batch p sub ne sz (show avoids B E from no)
    (fun T n => le_of_not_gt fun high => heavy ⟨E.card,T,n,high⟩)
  exact bad (add_edge p ok b h (next b (pos E)))

def vertices (U : Finset V) (A : Finset (Finset V)) := U.filter fun v => {v} ∉ A

theorem contains (sub : I ⊆ U) (free : avoids A I) : I ⊆ vertices U A :=
  fun _ h => mem_filter.mpr ⟨sub h,fun e => free _ e (singleton_subset_iff.mpr h)⟩

theorem cover (ok : Valid U m A q τ) (sub : E ⊆ vertices U A)
    (e : ∃ T ∈ A, T ⊆ E) : ∃ T ∈ A, 2 ≤ T.card ∧ T ⊆ E := by
  obtain ⟨T,h,a⟩ := e
  refine ⟨T,h,?_,a⟩
  have pos := card_pos.mpr (ok.edges T h).2.1
  by_contra! small
  obtain ⟨x,rfl⟩ := card_eq_one.mp (by omega : T.card = 1)
  exact (mem_filter.mp (sub (singleton_subset_iff.mp a))).2 h

theorem containers (p : Parameters m q τ)
    (edges : ∀ E ∈ H, E ⊆ U ∧ E.Nonempty ∧ E.card ≤ m) :
    ∃ decode : Finset V → Finset (Finset V), ∀ I ⊆ U, avoids H I →
      ∃ S ⊆ I, τ*S.card ≤ 4*m*q*U.card ∧
        I ⊆ vertices U (decode S) ∧ mass q (decode S) ≤ 2*q*U.card ∧
        (∀ T ∈ decode S, T.card ≤ m) ∧
        ∀ E ∈ H, E ⊆ vertices U (decode S) → ∃ T ∈ decode S, 2 ≤ T.card ∧ T ⊆ E := by
  have zero : Valid U m ∅ q τ := by
    refine ⟨by simp,by simp,?_⟩
    intro L _ s
    have h := p.pos
    have k := h.trans_le p.small
    simp only [part,filter_empty,mass,sum_empty]
    positivity
  obtain ⟨f,g⟩ := solve p edges zero
  refine ⟨f,?_⟩
  intro I sub free
  obtain ⟨S,k,c,d⟩ := g I sub free (by simp [avoids])
  obtain ⟨ok,a,b⟩ := d S Subset.rfl k
  exact ⟨S,k,by simpa [mass] using c,contains sub a,ok.total p,fun T e => (ok.edges T e).2.2,
    fun _ e u => cover ok u (b _ e)⟩
end
end AHC.Containers
