import AsymptoticHadwiger.Induced

namespace AHC.Path
open Finset
variable {ι : Type} {G : SimpleGraph ℕ} {S T U : Finset ℕ} {x y z : ℕ}
  {c : ℕ → Bool} {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ}

def Marked (hit : ι → ℕ → Prop) (U : Finset ℕ) (x : ℕ) : Prop :=
  ∃ j, hit j x ∧ ∀ i ∈ U, hit j i → i = x

theorem Marked.mono (m : Marked hit U x) (s : S ⊆ U) : Marked hit S x := by
  obtain ⟨j,h,o⟩ := m
  exact ⟨j,h,fun i hi => o i (s hi)⟩

structure Growth (G : SimpleGraph ℕ) (U : Finset ℕ) (w : ℕ → ℝ)
    (hit : ι → ℕ → Prop) (r : ℝ) : Prop where
  factor : 1 < r
  positive : ∀ v ∈ U, 0 < w v
  grow : ∀ T ⊆ U, Joined G T → ∀ j, (∃ v ∈ T, hit j v) →
    ∀ I ⊆ T, G.IsIndepSet ↑I → (∀ v ∈ I, ¬hit j v) →
      (1+r) * ∑ i ∈ I, w i < ∑ i ∈ T, w i

theorem Proper.mono (p : Proper G T c) (s : S ⊆ T) : Proper G S c :=
  fun _ a _ b => p (s a) (s b)

theorem Proper.flip (p : Proper G T c) : Proper G T (fun i => !(c i)) := by
  intro x hx y hy e
  simpa using p hx hy e

theorem Proper.side (p : Proper G T c) (q : Bool → Prop)
    [DecidablePred q] (uniq : ∀ i j, q i → q j → i = j) :
    G.IsIndepSet ↑(T.filter fun i => q (c i)) := by
  intro i hi j hj _ a
  obtain ⟨mi,qi⟩ := mem_filter.mp hi
  obtain ⟨mj,qj⟩ := mem_filter.mp hj
  exact p mi mj a (uniq _ _ qi qj)

namespace Growth
variable (h : Growth G U w hit r)
include h

theorem restrict (s : T ⊆ U) : Growth G T w hit r :=
  ⟨h.factor,fun x hx => h.positive x (s hx),fun _ a => h.grow _ (a.trans s)⟩

theorem half (sub : T ⊆ U) (j : Joined G T) (mx : Marked hit U x) (hx : x ∈ T)
    {I : Finset ℕ} (inside : I ⊆ T) (ind : G.IsIndepSet ↑I) (miss : x ∉ I) :
    2 * ∑ i ∈ I, w i < ∑ i ∈ T, w i := by
  obtain ⟨l,hl,o⟩ := mx
  apply lt_of_le_of_lt _ (h.grow T sub j l ⟨_,hx,hl⟩ I inside ind
    (fun i hi hi' => miss (o i (sub (inside hi)) hi' ▸ hi)))
  exact mul_le_mul_of_nonneg_right (by linarith [h.factor])
    (sum_nonneg fun i hi => (h.positive _ (sub (inside hi))).le)

/-- In a connected bipartite subset all private vertices have the same colour. -/
theorem same (sub : T ⊆ U) (j : Joined G T) (p : Proper G T c)
    (hx : x ∈ T) (hy : y ∈ T) (mx : Marked hit U x) (my : Marked hit U y) :
    c x = c y := by
  by_contra ne
  have a := h.half sub j my hy (filter_subset _ _)
    (p.side (fun b => b = c x) (fun _ _ a b => a.trans b.symm))
    (fun m => ne (mem_filter.mp m).2.symm)
  have b := h.half sub j mx hx (filter_subset _ _)
    (p.side (fun b => b ≠ c x) (by intro i k; cases i <;> cases k <;> cases c x <;> simp))
    (by simp)
  have eq := sum_filter_add_sum_filter_not T (fun i => c i = c x) w
  change 2 * ∑ i ∈ T.filter (fun i => ¬ c i = c x), w i < _ at b
  linarith

/-- After removing both ends, no remaining vertex of the same colour is private. -/
theorem after_both (sub : T ⊆ U) (j : Joined G T) (p : Proper G T c)
    (hx : x ∈ T) (hy : y ∈ T.erase x) (hz : z ∈ (T.erase x).erase y)
    (mx : Marked hit U x) (my : Marked hit U y) (mz : Marked hit ((T.erase x).erase y) z) (colour : c x = c z)
    (rest : Joined G ((T.erase x).erase y)) : False := by
  let E := T.filter fun i => c i = c x
  let O := T.filter fun i => ¬ c i = c x
  have hyt := (mem_erase.mp hy).2
  have eq := h.same sub j p hx hyt mx my
  have xe : x ∈ E := mem_filter.mpr ⟨hx,rfl⟩
  have ye : y ∈ E := mem_filter.mpr ⟨hyt,eq.symm⟩
  have es : E ⊆ T := filter_subset _ _
  have ei : G.IsIndepSet ↑E := p.side (fun b => b = c x) (fun _ _ a b => a.trans b.symm)
  have oi : G.IsIndepSet ↑O :=
    p.side (fun b => b ≠ c x) (by intro i k; cases i <;> cases k <;> cases c x <;> simp)
  have os : O ⊆ (T.erase x).erase y := by
    intro i hi
    obtain ⟨m,ne⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun e => ne (e.symm ▸ eq.symm),
      mem_erase.mpr ⟨fun e => ne (congrArg c e),m⟩⟩
  have test (a) (ha : a ∈ E) (ma : Marked hit U a) :
      2 * ((∑ i ∈ E, w i) - w a) < ∑ i ∈ T, w i := by
    rw [← sum_erase_eq_sub ha]
    exact h.half sub j ma (es ha) ((erase_subset _ _).trans es)
      (fun _ a _ b => ei (erase_subset _ _ a) (erase_subset _ _ b)) (notMem_erase _ _)
  have smaller := h.restrict ((erase_subset y (T.erase x)).trans ((erase_subset x T).trans sub))
  have s := smaller.half Subset.rfl rest mz hz os oi (fun m => (mem_filter.mp m).2 colour.symm)
  rw [sum_erase_eq_sub hy,sum_erase_eq_sub hx] at s
  have full : (∑ i ∈ E, w i)+(∑ i ∈ O, w i) = ∑ i ∈ T, w i :=
    sum_filter_add_sum_filter_not _ _ _
  linarith [test x xe mx,test y ye my]

/-- Two removable private vertices preclude a third private vertex. -/
theorem two_ends (sub : T ⊆ U) (j : Joined G T) (p : Proper G T c)
    (hx : x ∈ T) (hy : y ∈ T.erase x) (hz : z ∈ (T.erase x).erase y)
    (mx : Marked hit U x) (my : Marked hit U y) (mz : Marked hit U z)
    (rest : Joined G ((T.erase x).erase y)) : False := by
  have ts := (erase_subset y (T.erase x)).trans (erase_subset x T)
  exact h.after_both sub j p hx hy hz mx my (mz.mono (ts.trans sub))
    (h.same sub j p hx (ts hz) mx mz) rest

end Growth
end AHC.Path
