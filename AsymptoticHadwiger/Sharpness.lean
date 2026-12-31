import AsymptoticHadwiger.Basic

/-! Complete bipartite examples in the sharpness paragraph of Section 16.
The right side indexes all possible choices of colours on the left. -/

namespace AHC
open Finset

theorem bipartite_minor_bound (A B : Type) [Fintype A] :
    HadAtMost (completeBipartiteGraph A B) (Fintype.card A + 1) := by
  classical
  intro n M
  let tag (i : Fin n) := if e : ∃ a, Sum.inl a ∈ M.branch i then some e.choose else none
  have inj : Function.Injective tag := by
    intro i j h
    by_contra ne
    unfold tag at h
    split_ifs at h with a b b
    · have eq := Option.some.inj h
      have hi := a.choose_spec
      rw [eq] at hi
      exact Set.disjoint_left.mp (M.disjoint ne) hi b.choose_spec
    · obtain ⟨x,hx,y,hy,ha⟩ := M.touch ne
      cases x with
      | inl u => exact a ⟨u,hx⟩
      | inr u =>
        cases y with
        | inl v => exact b ⟨v,hy⟩
        | inr v => simp at ha
  simpa using Fintype.card_le_of_injective tag inj

theorem bipartite_upper (A B : Type) [Fintype A] :
    Choosable (completeBipartiteGraph A B) (Fintype.card A + 1) := by
  classical
  intro C L h
  choose left hl using fun a : A => card_pos.mp
    ((Nat.succ_pos _).trans_le (h (.inl a)))
  have available (b : B) : ∃ c ∈ L (.inr b), c ∉ univ.image left := by
    apply exists_mem_notMem_of_card_lt_card
    exact card_image_le.trans_lt (by simpa using h (.inr b))
  choose right hr hn using available
  refine ⟨Sum.elim left right, ?_, ?_⟩
  · rintro (a | b)
    · exact hl a
    · exact hr b
  · rintro (a|b) (x|y) ha
    · simp at ha
    · exact fun e => hn y (mem_image.mpr ⟨a,mem_univ _,e⟩)
    · exact fun e => hn b (mem_image.mpr ⟨x,mem_univ _,e.symm⟩)
    · simp at ha

abbrev exampleGraph (a : ℕ) := completeBipartiteGraph (Fin a) (Fin a → Fin a)

theorem bipartite_lower (a : ℕ) : ¬ Choosable (exampleGraph a) a := by
  classical
  let L : Fin a ⊕ (Fin a → Fin a) → Finset (Fin a × Fin a) :=
    Sum.elim (fun i => univ.image fun j => (i,j)) (fun f => univ.image fun i => (i,f i))
  have size (v) : a ≤ (L v).card := by
    cases v with
    | inl i =>
      simp only [L,Sum.elim_inl]
      rw [card_image_of_injective _ (by intro x y h; exact (Prod.mk.inj h).2)]
      simp
    | inr f =>
      simp only [L,Sum.elim_inr]
      rw [card_image_of_injective _ (by intro x y h; exact (Prod.mk.inj h).1)]
      simp
  intro hc
  obtain ⟨c,h,proper⟩ := hc _ L size
  have left (i : Fin a) : ∃ j, (i,j) = c (.inl i) := by
    simpa [L] using h (.inl i)
  choose f hf using left
  obtain ⟨i,_,hi⟩ := mem_image.mp (show c (.inr f) ∈ univ.image (fun i => (i,f i))
    from h (.inr f))
  exact proper (v := .inl i) (w := .inr f) (by simp [exampleGraph]) ((hf i).symm.trans hi)

/-- Sharpness for all s ≥ 3 and all t = a+2. -/
theorem sharpness (a s : ℕ) (hs : 3 ≤ s) :
    HadAtMost (exampleGraph a) (a+1) ∧ (exampleGraph a).CliqueFree s ∧
    listChromatic (exampleGraph a) = a+1 := by
  have col : (exampleGraph a).Colorable 2 := by
    simpa using (SimpleGraph.CompleteBipartiteGraph.bicoloring (Fin a) (Fin a → Fin a)).colorable
  refine ⟨by simpa using bipartite_minor_bound (Fin a) (Fin a → Fin a),
    col.cliqueFree hs, le_antisymm ?_ ?_⟩
  · apply listChromatic_le_iff.mpr
    simpa using bipartite_upper (Fin a) (Fin a → Fin a)
  · exact Nat.succ_le_of_lt (lt_of_not_ge fun h => bipartite_lower a (listChromatic_le_iff.mp h))

end AHC
