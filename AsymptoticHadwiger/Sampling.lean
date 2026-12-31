import AsymptoticHadwiger.SampleMass
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}

open scoped Classical

structure Sampled (d : Data) (q y : ℝ) (S : Names) : Prop where
  sub : S ⊆ d.O
  light : ∀ J ⊆ S, term d q y J < 1
  separate : ∀ J ⊆ S, d.G.IsIndepSet ↑J → ∀ i ∈ d.A, (J ∩ exceptional d q y i).card ≤ 1

theorem Sampled.mono (s : Sampled d q y S) (b : B ⊆ S) : Sampled d q y B :=
  ⟨b.trans s.sub,fun J m => s.light J (m.trans b),fun J m => s.separate J (m.trans b)⟩

theorem Sampled.mass_le (s : Sampled d q y S) : mass d q y S ≤ (2:ℝ)^S.card := by
  have b := sum_le_sum (s := S.powerset) fun J m => (s.light J (mem_powerset.mp m)).le
  simpa [mass] using b

def shared (d : Data) (q y : ℝ) (x : ℕ) :=
  (d.A.filter (fun i => x ∈ exceptional d q y i)).biUnion (exceptional d q y)

theorem shared_size (h : Extremal p F U d) (ny : 0 ≤ y) (m : x ∈ d.O) :
    ((shared d p.q y x).card:ℝ) ≤ (y * (p.R * p.ρ))^2 := by
  let A := d.A.filter (fun i => x ∈ exceptional d p.q y i)
  let a := y * (p.R * p.ρ)
  have g : (A.card:ℝ) ≤ a := memberships h ny m
  have b : ∑ i ∈ A, ((exceptional d p.q y i).card:ℝ) ≤ A.card * a := by
    simpa using sum_le_sum (s := A) (g := fun _ => a) fun i k =>
      exceptional_card h ny (mem_filter.mp k).1
  rw [sq]
  refine le_trans ?_ (b.trans (mul_le_mul_of_nonneg_right g ((Nat.cast_nonneg _).trans g)))
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

theorem Sampled.adjoin (h : Sampled d q y S) (nq : 0 ≤ q) (ny : 0 ≤ y)
    (m : v ∈ d.O) (b : increment d q y S v < 1)
    (safe : v ∉ S.biUnion (shared d q y)) : Sampled d q y (insert v S) := by
  refine ⟨insert_subset m h.sub,?_,?_⟩
  · intro J s
    by_cases a : v ∈ J
    · have sub : J.erase v ⊆ S := by
        intro j t
        exact (mem_insert.mp (s (mem_erase.mp t).2)).resolve_left (mem_erase.mp t).1
      have u := single_le_sum (s := S.powerset) (f := fun I => term d q y (insert v I))
        (fun _ _ => term_nn nq ny _ _) (mem_powerset.mpr sub)
      rw [insert_erase a] at u
      exact u.trans_lt b
    exact h.light J (fun j t => (mem_insert.mp (s t)).resolve_left (by rintro rfl; contradiction))
  intro J s ind i ai
  by_cases a : v ∈ exceptional d q y i
  · apply card_le_one.mpr
    have eq : ∀ j ∈ J ∩ exceptional d q y i, j = v := by
      intro j t
      rcases mem_inter.mp t with ⟨t,u⟩
      exact (mem_insert.mp (s t)).resolve_right fun z =>
        safe (mem_biUnion.mpr ⟨j,z,mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨ai,u⟩,a⟩⟩)
    exact fun x hx y hy => (eq x hx).trans (eq y hy).symm
  have w : J ∩ exceptional d q y i ⊆ S := by
    intro j t
    exact (mem_insert.mp (s (mem_inter.mp t).1)).resolve_left (by
      rintro rfl; exact a (mem_inter.mp t).2)
  have g := h.separate _ w
    (fun _ u _ k => ind (mem_inter.mp u).1 (mem_inter.mp k).1) i ai
  simpa only [inter_assoc,inter_self] using g

theorem Sampled.pair (a : Sampled d q y (insert x S)) (b : Sampled d q y (insert v S))
    (e : d.G.Adj x v) : Sampled d q y (insert x (insert v S)) := by
  have part (J : Names) (s : J ⊆ insert x (insert v S)) (h : d.G.IsIndepSet ↑J) :
      J ⊆ insert x S ∨ J ⊆ insert v S := by
    by_cases m : x ∈ J
    · left
      intro i u
      rcases mem_insert.mp (s u) with rfl|z
      · exact mem_insert_self _ _
      exact mem_insert_of_mem ((mem_insert.mp z).resolve_left
        (by rintro rfl; exact h m u e.ne e))
    exact Or.inr fun i u => (mem_insert.mp (s u)).resolve_left (by rintro rfl; contradiction)
  refine ⟨insert_subset (a.sub (mem_insert_self _ _)) b.sub,?_,?_⟩
  · intro J s
    by_cases ind : d.G.IsIndepSet ↑J
    · exact (part J s ind).elim (a.light J) (b.light J)
    simp [term,ind]
  intro J s ind
  exact (part J s ind).elim (fun t => a.separate J t ind) (fun t => b.separate J t ind)
end
end AHC.State.Sample
