import AsymptoticHadwiger.Retained

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {x : ℕ} {Q N : Names}

structure ContainsClosed (d : Data) (x : ℕ) (N : Names) : Prop where
  self : x ∈ N
  edge : ∀ y ∈ d.O ∪ d.A, d.G.Adj x y → y ∈ N
  mark : ∀ e ∈ d.marks, e.2 = x → e.1 ∈ N

theorem ContainsClosed.add_row (c : ContainsClosed d x N) (v : Valid p F U d)
    (hx : x ∈ d.O) (r : Row p d Q) (n : ¬(Q ∩ N).Nonempty)
    (b : Pass p.q p.θ d.E (insert x Q)) : Row p d (insert x Q) := by
  have out (i) (a : i ∈ Q) (t : i ∈ N) : False := n ⟨i,mem_inter.mpr ⟨a,t⟩⟩
  have old (i) (a : i ∈ insert x Q) (l : i ∈ d.L) : i ∈ Q :=
    (mem_insert.mp a).resolve_left (fun e => v.off hx (e ▸ l))
  refine ⟨insert_subset (mem_union_left _ hx) r.sub,?_,?_,?_,b⟩
  · intro i hi oi j hj aj e
    rcases mem_insert.mp hi with rfl|u <;> rcases mem_insert.mp hj with rfl|w
    · exact e.ne rfl
    · exact out _ w (c.edge _ aj e)
    · exact out _ u (c.edge _ (mem_union_left _ oi) e.symm)
    · exact r.edge _ u oi _ w aj e
  · exact fun i hi li j hj lj => r.label _ (old _ hi li) li _ (old _ hj lj) lj
  · intro e he i j
    have u := old _ i (v.marks _ he).1
    exact r.mark e he u ((mem_insert.mp j).resolve_left (fun z => out _ u (c.mark _ he z)))

theorem Extremal.closed_demand (h : Extremal p F U d) (ht : 0 < p.θ) (hx : x ∈ d.O)
    (c : ContainsClosed d x N) :
    value p d - lossBound p p.β (project {x} d.E) ≤ ∑ i ∈ N, due p d i := by
  have live : x ∈ d.live := mem_union_left _ hx
  have a := admissible_project h.toValid {x}
  obtain ⟨μ,m⟩ := h.augmented a
  obtain ⟨S,s,good,large⟩ := m.retained h.toValid a p.hb ht
  apply large.trans (m.hit s N ?_)
  intro Q hQ
  have r := good Q hQ
  by_contra n
  have out : x ∉ Q := fun u => n ⟨x,mem_inter.mpr ⟨u,c.self⟩⟩
  have pass := r.insert _ (h.singleton live).pass le_rfl
  rw [singleton_union] at pass
  have b := h.dual _ (c.add_row h.toValid hx r.row n pass)
  rw [sum_insert out] at b
  have lo := h.due_lower live
  have up : due p d x ≤ 1 := by
    unfold due
    split
    · exact le_rfl
    exact div_le_self zero_le_one (by linarith [p.hl])
  have tight := r.tight
  unfold slack at tight
  linarith only [b,tight,lo,mul_le_of_le_one_left (h.nn _ live) up]

theorem Extremal.active_card (h : Extremal p F U d) : d.A.card ≤ p.t := by
  obtain ⟨b⟩ := h.model
  exact b.clique_bound h.minor (h.active.trans subset_union_right)
    (fun _ u _ v n => h.actual _ (h.active u) _ (h.active v) (h.clique _ u _ v n))

theorem Extremal.degree (h : Extremal p F U d) (ht : 0 < p.θ) (hx : x ∈ d.O) :
    value p d - lossBound p p.β (project {x} d.E) ≤
      1 + (neighbours d x).card + (p.t:ℝ) + (incident d x).card := by
  let M := (incident d x).image Prod.fst
  let N := insert x ((neighbours d x ∪ d.A) ∪ M)
  have c : ContainsClosed d x N := by
    refine ⟨mem_insert_self _ _,?_,?_⟩
    · intro y hy e
      exact mem_insert_of_mem (mem_union_left _ (mem_union.mpr
        ((mem_union.mp hy).imp_left (fun o => mem_neighbours.mpr ⟨o,e.symm⟩))))
    · intro e he b
      exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem Prod.fst
        (show e ∈ incident d x from mem_filter.mpr ⟨he,Or.inr b⟩)))
  have k : N.card ≤ 1 + (neighbours d x).card + p.t + (incident d x).card := by
    have m : M.card ≤ (incident d x).card := card_image_le
    have a := h.active_card
    have b := card_insert_le x ((neighbours d x ∪ d.A) ∪ M)
    have j := card_union_le (neighbours d x ∪ d.A) M
    have i := card_union_le (neighbours d x) d.A
    unfold N
    omega
  apply (h.closed_demand ht hx c).trans
  have u (i) (_ : i ∈ N) : due p d i ≤ 1 := by
    unfold due
    split
    · exact le_rfl
    exact div_le_self zero_le_one (by linarith [p.hl])
  apply (sum_le_sum u).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast k

end
end AHC.State
