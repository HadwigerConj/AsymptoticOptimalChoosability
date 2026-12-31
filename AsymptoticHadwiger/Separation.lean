import AsymptoticHadwiger.Statements
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-! A finite separation argument for the covering problem and the local
distribution lemma. Each row is represented by its scaled incidence vector. -/
namespace AHC
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {R : Finset V → Prop} {B : ℝ}

def attainable (R : Finset V → Prop) (B : ℝ) : Set (V → ℝ) :=
  {d | ∃ μ : Finset V → ℝ, (∀ I, 0 ≤ μ I) ∧ (∀ I, μ I ≠ 0 → R I) ∧
    (∑ I, μ I) = B ∧ ∀ v, marginal μ v = d v}

theorem attainable_convex (R : Finset V → Prop) (B : ℝ) :
    Convex ℝ (attainable R B) := by
  rintro _ ⟨μ,m,r,s,q⟩ _ ⟨ν,n,r',s',q'⟩ a b ha hb eq
  refine ⟨fun I => a * μ I + b * ν I,fun I =>
    add_nonneg (mul_nonneg ha (m I)) (mul_nonneg hb (n I)),?_,?_,?_⟩
  · intro I h
    by_contra f
    have h1 := not_ne_iff.mp (mt (r I) f)
    have h2 := not_ne_iff.mp (mt (r' I) f)
    simp [h1,h2] at h
  · rw [sum_add_distrib,← mul_sum,← mul_sum,s,s',← add_mul,eq,one_mul]
  · intro v
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← q v,← q' v]
    unfold marginal
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split <;> simp_all only [mul_zero,add_zero]

def pointMass (B : ℝ) (I : Finset V) (x : V) := if x ∈ I then B else 0

theorem points_in (hB : 0 ≤ B) :
    pointMass B '' {I | R I} ⊆ attainable R B := by
  rintro _ ⟨I,hi,rfl⟩
  refine ⟨atom I B,fun J => by unfold atom; split <;> simp [hB],?_,atom_total,atom_marginal⟩
  intro J h
  by_cases e : J = I
  · exact e.symm ▸ (show R I from hi)
  · exact (h (if_neg e)).elim

def coeff (f : (V → ℝ) →L[ℝ] ℝ) (v : V) := f (Pi.single v 1)

theorem coeff_sum (f : (V → ℝ) →L[ℝ] ℝ) (d : V → ℝ) :
    f d = ∑ v, d v * coeff f v := by
  have e : ∑ v, d v • (Pi.single v 1 : V → ℝ) = d := by
    ext x
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← e,map_sum]
  simp only [map_smul,smul_eq_mul,coeff]

theorem coeff_row (f : (V → ℝ) →L[ℝ] ℝ) (I : Finset V) (B : ℝ) :
    f (pointMass B I) = B * ∑ v ∈ I, coeff f v := by
  rw [coeff_sum]
  simp only [pointMass,ite_mul,zero_mul,sum_ite_mem,univ_inter,mul_sum]

/-- Normalised separation for a hereditary family, with exact marginals.
No assumption on the availability of singletons is needed. -/
theorem exact_mass {d : V → ℝ} (hB : 0 < B) (hd : ∀ v, 0 ≤ d v)
    (empty : R ∅) (down : ∀ I, R I → ∀ J ⊆ I, R J)
    (test : ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      (∀ I, R I → ∑ v ∈ I, w v ≤ 1) → ∑ v, d v * w v ≤ B) :
    d ∈ attainable R B := by
  let K := pointMass B '' {I | R I}
  apply (convexHull_min (points_in hB.le) (attainable_convex R B))
  by_contra outside
  have fin : K.Finite := (Set.toFinite _).image _
  obtain ⟨f,u,sep,gt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ K) (fin.isCompact_convexHull ℝ).isClosed outside
  have upper (I) (hi : R I) : B * ∑ v ∈ I, coeff f v < u := by
    rw [← coeff_row]
    exact sep _ (subset_convexHull ℝ K ⟨I,hi,rfl⟩)
  have pos : 0 < u := by simpa using upper ∅ empty
  let w := fun v => max (coeff f v) 0
  have bound (I) (hi : R I) : ∑ v ∈ I, B * w v / u ≤ 1 := by
    let J := I.filter fun v => 0 ≤ coeff f v
    have eq : ∑ v ∈ I, w v = ∑ v ∈ J, coeff f v := by
      unfold J
      rw [sum_filter]
      exact sum_congr rfl fun v _ => by
        unfold w
        split
        · exact max_eq_left (by assumption)
        · exact max_eq_right (le_of_not_ge (by assumption))
    simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
    rw [eq,← div_eq_mul_inv,div_le_iff₀ pos,one_mul]
    exact (upper J (down I hi J (filter_subset _ _))).le
  have b := test _ (fun v => div_nonneg (mul_nonneg hB.le (le_max_right _ _)) pos.le) bound
  have e : ∑ v, d v * (B * w v / u) = B * (∑ v, d v * w v) / u := by
    simp only [div_eq_mul_inv,mul_sum,sum_mul]
    exact sum_congr rfl fun v _ => by ring
  rw [e,div_le_iff₀ pos] at b
  apply gt.not_ge
  rw [coeff_sum]
  exact le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hd v))
    (le_of_mul_le_mul_left b hB)

end
end AHC
