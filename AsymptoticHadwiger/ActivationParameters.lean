import AsymptoticHadwiger.WindowPreparation

namespace AHC.Schedule
open Finset Coin Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n j : ℕ} {a B : ℝ}

theorem parameters {δ : ℝ} (d : 0 < δ) (p : 0 < a) :
    ∃ u : Schedule, u.Spaced ∧ (∃ N : ℕ, u.ξ*N = 1) ∧
      1000*u.ξ < δ ∧ u.ξ/10000000000 < a := by
  let e := min (1/10^8:ℝ) (min (δ/1000) a)
  have h : 0 < e := by unfold e; positivity
  obtain ⟨N,b⟩ := exists_nat_gt (1/e)
  have np := (show 0 < 1/e by positivity).trans b
  have z : 1/(N:ℝ) < e := (div_lt_iff₀' np).mpr ((div_lt_iff₀ h).mp b)
  obtain ⟨m,w⟩ := lt_min_iff.mp z
  obtain ⟨s,f⟩ := lt_min_iff.mp w
  obtain ⟨u,r,g⟩ := spaced_exists (by positivity) m
  refine ⟨u,g,⟨N,by rw [r,one_div_mul_cancel np.ne']⟩,?_,?_⟩
  · linarith only [s,r]
  linarith only [f,r,p]

/-- Trim each list and restrict the palette to the union of the trimmed lists. -/
theorem finite_lists {V : Type} [Fintype V] {G : SimpleGraph V}
    (colour : ∀ {C : Type} [Fintype C] [DecidableEq C] (L : V → Finset C),
      (∀ v, (L v).card = n) → ∃ f : V → C, (∀ v, f v ∈ L v) ∧
        ∀ ⦃v w⦄, G.Adj v w → f v ≠ f w) : Choosable G n := by
  intro C P large
  choose L sub size using fun v => exists_subset_card_eq (large v)
  let S := univ.biUnion L
  let J (v : V) : Finset S := (L v).attach.map
    ⟨fun j : ↥(L v) => ⟨j.1,mem_biUnion.mpr ⟨v,mem_univ _,j.2⟩⟩,
      fun _ _ e => Subtype.ext (show _ = _ from congrArg (fun x : S => x.val) e)⟩
  obtain ⟨f,h,r⟩ := colour J (by intro v; simp [J,size])
  refine ⟨fun v => (f v).val,?_,fun v w a e => r a (Subtype.ext e)⟩
  intro v
  obtain ⟨c,_,b⟩ := mem_map.mp (h v)
  change (f v).val ∈ P v
  rw [← b]
  exact sub v c.2

end
end AHC.Schedule
