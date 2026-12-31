import AsymptoticHadwiger.Distribution
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A finite expectation argument for list colouring. The potential is
the sum of exp(−p times the number of remaining colours) over uncoloured vertices. -/
namespace AHC
open Finset Real
variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {m : ℕ} {p : ℝ}

private theorem remaining (S : Finset V) (μ : Finset V → ℝ) (a : V → ℝ)
    (norm : ∑ I, μ I = 1) :
    (∑ I, μ I * ∑ v ∈ S \ I, a v) = ∑ v ∈ S, (1-marginal μ v)*a v := by
  have eq (I : Finset V) : S \ I = S.filter fun v => v ∉ I := by ext; simp
  simp only [eq, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [marginal, ← norm, ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun I _ => ?_
  by_cases hv : v ∈ I <;> simp [hv]

private theorem good_outcome (S U : Finset V) (a : V → ℝ)
    (d : Distribution G m U (fun _ => p)) :
    ∃ I ⊆ U, G.IsIndepSet ↑I ∧
      ∑ v ∈ S \ I, a v ≤ ∑ v ∈ S, (1-(if v ∈ U then p else 0))*a v := by
  obtain ⟨μ,h,norm,hm⟩ := d
  let B := ∑ v ∈ S, (1-(if v ∈ U then p else 0))*a v
  have e : (∑ I, μ I * ∑ v ∈ S \ I, a v) = ∑ I, μ I * B := by
    rw [remaining S μ a norm, ← sum_mul, norm, one_mul]
    simp only [hm,B]
  obtain ⟨I,hi,ne⟩ : ∃ I ∈ univ, μ I ≠ 0 := by
    by_contra! z
    have := sum_eq_zero z
    linarith
  by_contra! no
  have gt (J) (hj : μ J ≠ 0) : μ J * B < μ J * ∑ v ∈ S \ J, a v := by
    obtain ⟨sub,ind,_⟩ := h.valid J hj
    exact mul_lt_mul_of_pos_left (no J sub ind) (lt_of_le_of_ne (h.nonneg J) (Ne.symm hj))
  apply e.not_gt
  apply sum_lt_sum _ ⟨I,hi,gt I ne⟩
  intro J _
  by_cases z : μ J = 0
  · simp [z]
  · exact (gt J z).le

private theorem select (L : V → Finset C)
    (d : ∀ U : Finset V, Distribution G m U (fun _ => p))
    (R : Finset C) (S : Finset V)
    (h : (∑ v ∈ S, exp (-p * ((L v ∩ R).card : ℝ))) < 1) :
    ∃ f : V → Option C, (∀ v ∈ S, ∃ j ∈ L v ∩ R, f v = some j) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y := by
  induction R using Finset.induction_on generalizing S with
  | empty =>
    have z : (S.card : ℝ) < 1 := by simpa using h
    have z' : S.card < 1 := by exact_mod_cast z
    have eq : S = ∅ := card_eq_zero.mp (by omega)
    exact ⟨fun _ => none,by simp [eq],by simp [eq]⟩
  | @insert j R hj ih =>
    let U := S.filter fun v => j ∈ L v
    let a (v : V) := exp (-p * ((L v ∩ R).card : ℝ))
    obtain ⟨I,sub,ind,bnd⟩ := good_outcome S U a (d U)
    have small : (∑ v ∈ S \ I, a v) < 1 := by
      apply lt_of_le_of_lt (bnd.trans _) h
      apply sum_le_sum
      intro v hv
      by_cases jv : j ∈ L v
      · have eq : L v ∩ insert j R = insert j (L v ∩ R) := by ext; simp; grind
        rw [if_pos (show v ∈ U from mem_filter.mpr ⟨hv,jv⟩), eq,
          card_insert_of_notMem (by simp [hj]), Nat.cast_add, Nat.cast_one,
          mul_add, mul_one, Real.exp_add,mul_comm (exp _)]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-p)]) (exp_pos _).le
      · have eq : L v ∩ insert j R = L v ∩ R := by ext; simp; grind
        simp [U,jv,eq,a]
    obtain ⟨f,ok,proper⟩ := ih (S \ I) small
    have avoid (v) (hv : v ∈ S \ I) : f v ≠ some j := by
      obtain ⟨i,hi,e⟩ := ok v hv
      rw [e]
      exact fun h => hj (Option.some.inj h ▸ (mem_inter.mp hi).2)
    refine ⟨fun v => if v ∈ I then some j else f v, ?_, ?_⟩
    · intro v hv
      dsimp only
      split_ifs with z
      · exact ⟨j,mem_inter.mpr ⟨(mem_filter.mp (sub z)).2,mem_insert_self _ _⟩,rfl⟩
      · obtain ⟨i,hi,e⟩ := ok v (mem_sdiff.mpr ⟨hv,z⟩)
        exact ⟨i,mem_inter.mpr ⟨(mem_inter.mp hi).1,mem_insert_of_mem (mem_inter.mp hi).2⟩,e⟩
    · intro x hx y hy edge
      dsimp only
      split_ifs with ix iy iy
      · exact (ind ix iy edge.ne edge).elim
      · exact (avoid y (mem_sdiff.mpr ⟨hy,iy⟩)).symm
      · exact avoid x (mem_sdiff.mpr ⟨hx,ix⟩)
      · exact proper x (mem_sdiff.mpr ⟨hx,ix⟩) y (mem_sdiff.mpr ⟨hy,iy⟩) edge

/-- Realising constant marginals on arbitrary subsets gives a list colouring
when the expected number of uncovered vertices is strictly below one. -/
theorem colour_of_marginals {k : ℕ} (hp : 0 ≤ p)
    (d : ∀ U : Finset V, Distribution G m U (fun _ => p))
    (cost : (Fintype.card V : ℝ) * exp (-p*k) < 1) : Choosable G k := by
  classical
  intro C L size
  let R := univ.biUnion L
  have small : (∑ v, exp (-p*((L v ∩ R).card : ℝ))) < 1 := by
    have e : (∑ _v : V, exp (-p*k)) < 1 := by simpa using cost
    apply lt_of_le_of_lt _ e
    refine sum_le_sum fun v _ => exp_le_exp.mpr ?_
    have sub : L v ⊆ R := fun i hi => mem_biUnion.mpr ⟨v,mem_univ _,hi⟩
    rw [inter_eq_left.mpr sub]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast size v) (neg_nonpos.mpr hp)
  obtain ⟨f,ok,proper⟩ := select L d R univ small
  choose g hg eq using fun v => ok v (mem_univ v)
  exact ⟨g,fun v => (mem_inter.mp (hg v)).1,fun v w a e =>
    proper v (mem_univ v) w (mem_univ w) a (by rw [eq v,eq w,e])⟩

end AHC
