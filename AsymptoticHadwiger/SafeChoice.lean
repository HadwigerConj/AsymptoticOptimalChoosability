import AsymptoticHadwiger.Sampling
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}


theorem increment_pair (n : v ∉ S) (e : d.G.Adj x v) :
    increment d q y (insert v S) x = increment d q y S x := by
  unfold increment
  rw [split_powerset_sum n,add_eq_left]
  exact sum_eq_zero fun J _ => term_of_pair (mem_insert_self x _)
    (mem_insert_of_mem (mem_insert_self v J)) e

def avoid (d : Data) (q y c : ℝ) (S : Names) :=
  (S ∪ S.biUnion (shared d q y)) ∪
    ((d.O \ S).filter fun v => c ≤ increment d q y S v)

theorem fresh (m : v ∉ avoid d q y c S) : v ∉ S :=
  fun k => m (mem_union_left _ (mem_union_left _ k))

theorem cheap (m : v ∈ d.O) (n : v ∉ avoid d q y c S) :
    increment d q y S v < c :=
  lt_of_not_ge fun b => n (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,fresh n⟩,b⟩))

structure Ready (d : Data) (q y a c : ℝ) (S : Names) : Prop extends Sampled d q y S where
  room : mass d q y S ≤ a + S.card * c

theorem Sampled.start (s : Sampled d q y S) (a0 : (2:ℝ)^S.card ≤ a) (nc : 0 ≤ c) :
    Ready d q y a c S :=
  ⟨s,(s.mass_le.trans a0).trans (le_add_of_nonneg_right (by positivity))⟩

theorem Ready.add (s : Ready d q y a c S) (nq : 0 ≤ q) (ny : 0 ≤ y)
    (lc : c ≤ 1) (m : v ∈ d.O) (n : v ∉ avoid d q y c S) :
    Ready d q y a c (insert v S) := by
  have f := fresh n
  have z := cheap m n
  refine ⟨s.toSampled.adjoin nq ny m (z.trans_le lc)
    (fun r => n (mem_union_left _ (mem_union_right _ r))),?_⟩
  rw [insert_mass f,card_insert_of_notMem f,Nat.cast_add,Nat.cast_one]
  linarith only [s.room,z]

theorem Ready.pair (s : Ready d q y a c S) (nq : 0 ≤ q) (ny : 0 ≤ y) (lc : c ≤ 1)
    (mx : x ∈ d.O) (nx : x ∉ avoid d q y c S)
    (mv : v ∈ d.O) (nv : v ∉ avoid d q y c S) (e : d.G.Adj x v) :
    Ready d q y a c (insert x (insert v S)) := by
  have sx := s.add nq ny lc mx nx
  have sv := s.add nq ny lc mv nv
  refine ⟨sx.toSampled.pair sv.toSampled e,?_⟩
  have n : x ∉ insert v S := by simp [e.ne,fresh nx]
  rw [insert_mass n,increment_pair (fresh nv) e,card_insert_of_notMem n,Nat.cast_add,Nat.cast_one]
  linarith only [sv.room,cheap mx nx]

theorem avoid_le (h : Extremal p F U d) (ny : 0 ≤ y) (pc : 0 < c) (s : S ⊆ d.O) :
    ((avoid d p.q y c S).card:ℝ) ≤ S.card + S.card * (y * (p.R * p.ρ))^2 +
      (y * p.R * mass d p.q y S + S.card * (y^2 * p.R * p.ρ)) / c := by
  let D := (d.O \ S).filter fun v => c ≤ increment d p.q y S v
  have u : (D.card:ℝ) * c ≤ ∑ v ∈ D, increment d p.q y S v := by
    simpa using sum_le_sum (s := D) (f := fun _ => c)
      (fun v m => (mem_filter.mp m).2)
  have l : Disjoint S D := disjoint_left.mpr fun _ m k =>
    (mem_sdiff.mp (mem_filter.mp k).1).2 m
  have b := (le_div_iff₀ pc).mpr (u.trans (total_increments h ny s l))
  have bound (I J : Names) : ((I ∪ J).card:ℝ) ≤ I.card + (J.card:ℝ) := by
    exact_mod_cast card_union_le I J
  refine (bound _ _).trans (add_le_add ((bound _ _).trans (add_le_add le_rfl ?_)) b)
  have g := sum_le_sum (s := S) fun i m => shared_size h ny (s m)
  rw [← Nat.cast_sum,sum_const,nsmul_eq_mul] at g
  exact (Nat.cast_le.mpr card_biUnion_le).trans g
end
end AHC.State.Sample
