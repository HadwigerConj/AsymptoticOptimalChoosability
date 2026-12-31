import AsymptoticHadwiger.ConflictDemand
import AsymptoticHadwiger.ActualGrowth
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {I : Images} {Q : Names}

/-- If a retained row allows v to replace a set of its ordinary neighbours,
some replaced neighbour sees each prescribed active neighbour of v,
provided the projection for that label is included. -/
theorem replacement_contact (e : Extremal p F U d) (room : Room p)
    (vo : v ∈ d.O) (lab : j ∈ d.A) (adj : d.G.Adj v j)
    (r : Retained p d I p.β Q) (pr : project {j} d.E ≤ I)
    (sub : T ⊆ Q) (neigh : ∀ x ∈ T, x ∈ d.O ∧ d.G.Adj v x)
    (out : v ∉ Q) (new : Row p d (insert v (Q \ T))) :
    ∃ x ∈ T, d.G.Adj x j := by
  have weight : d.w v < (∑ t ∈ T, d.w t) + p.β := by
    have a := e.dual _ new
    rw [sum_insert (fun h => out (mem_sdiff.mp h).1)] at a
    have b := r.tight
    unfold slack at b
    rw [← sum_sdiff sub] at b
    linarith only [a,b]
  have nt : T.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at weight
    have z := e.due_lower (mem_union_left _ vo)
    rw [due,if_neg (e.off vo),one_div,inv_mul_eq_div] at z
    linarith only [weight,(le_div_iff₀ (by linarith [p.hl] : 0 < p.L)).mp z,
      mul_le_mul_of_nonneg_left p.hl p.hb.le,p.hb]
  have toOrd : T ⊆ d.O := fun x m => (neigh x m).1
  have notin : v ∉ T := fun m => out (sub m)
  have joined (Y : Names) (s : Y ⊆ T) : Joined d.G (insert v Y) := by
    induction Y using Finset.induction_on with
    | empty => exact Joined.single _
    | @insert x Y _ ih =>
      rw [insert_comm]
      exact (ih ((subset_insert _ _).trans s)).add (mem_insert_self _ _)
        (neigh x (s (mem_insert_self _ _))).2
  by_contra! miss
  have label := e.active lab
  have uniq (x) (m : x ∈ insert j T) (l : x ∈ d.L) : x = j :=
    (mem_insert.mp m).resolve_right (fun h => e.off (toOrd h) l)
  have row : Row p d (insert j T) := by
    have pass := r.insert _ (e.singleton (mem_union_right _ label)).pass pr
    rw [singleton_union] at pass
    refine ⟨insert_subset (mem_union_right _ label) (toOrd.trans subset_union_left),
      ?_,?_,?_,pass.mono (insert_subset_insert _ sub)⟩
    · intro x h o y k m
      have a := (mem_insert.mp h).resolve_left (fun eq => e.off o (eq.symm ▸ label))
      rcases mem_insert.mp k with rfl|b
      · exact miss _ a
      exact r.row.edge x (sub a) o _ (sub b) m
    · intro x h o y k m b
      exact (e.actual _ o _ m b).ne ((uniq _ h o).trans (uniq _ k m).symm)
    intro a h m n
    obtain ⟨u,_,neq,b⟩ := e.marks a h
    have eq := uniq _ m u
    exact neq (eq.trans (uniq _ n (b.resolve_right (fun l => l (eq.symm ▸ lab)))).symm)
  have move : Move p d (insert v T) T j := by
    refine ⟨insert_subset vo toOrd,subset_insert _ _,nt,.inr lab,row,
      (joined _ Subset.rfl).add (mem_insert_self _ _) adj,?_⟩
    exact fun i m ne => ⟨j,mem_insert_self _ _,
      e.actual _ label _ (e.active m) (e.clique _ lab _ m ne)⟩
  have gr := (le_div_iff₀ (by linarith [p.hl] : 0 < p.L)).mp (move.estimate e)
  rw [sum_insert notin,card_insert_of_notMem notin,Nat.cast_add,Nat.cast_one] at gr
  have gap : p.β < (p.β * (1-p.θ) - p.τ) * p.L :=
    lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg zero_le_one p.hu.le)) room.margin
  have nn : 0 ≤ ∑ t ∈ T, d.w t := sum_nonneg (fun _ m => e.nn _ (r.row.sub (sub m)))
  linarith only [gr,weight,mul_le_mul_of_nonneg_right p.hl nn,gap,
    mul_nonneg (p.hb.trans gap).le (Nat.cast_nonneg T.card)]

end
end AHC.State.Sample
