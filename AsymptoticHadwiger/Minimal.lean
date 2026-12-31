import AsymptoticHadwiger.NoThree
import AsymptoticHadwiger.Numbering

namespace AHC.Path
open Finset
variable {ι : Type} {G : SimpleGraph ℕ} {U T : Finset ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ}

/-- The structural part of Lemma 8 needs only privacy at the noncut vertices.
This form also applies to a component with several attachments in Lemma 11. -/
theorem Growth.path_of_noncut (h : Growth G U w hit r) (j : Joined G U)
    (privateEnds : ∀ v ∈ U, Joined G (U.erase v) → Marked hit U v) :
    U.card = 1 ∨ ∃ f n, Line G U f n ∧ vertices f n = U ∧ 0 < n ∧ n % 2 = 0 ∧
      Marked hit U (f 0) ∧ Marked hit U (f n) := by
  obtain ⟨x⟩ := (joined_iff.mp j).nonempty
  by_cases one : U.card = 1
  · exact .inl one
  right
  have lt (v) (hv : v ∈ U) : {v} ⊂ U := by
    refine ⟨singleton_subset_iff.mpr hv, fun sub => ?_⟩
    have eq := Subset.antisymm (singleton_subset_iff.mpr hv) sub
    exact one (by rw [← eq,card_singleton])
  obtain ⟨a,ha,_,ja,_⟩ := j.last (lt x.val x.property) (.single _)
  obtain ⟨b,hb,nb,jb,_⟩ := j.last (lt a ha) (.single _)
  have ab : a ≠ b := fun e => nb (by simp [e])
  have ma := privateEnds a ha ja
  have mb := privateEnds b hb jb
  obtain ⟨f,n,l,p,q⟩ := j.line ha hb
  have len : 0 < n := Nat.pos_of_ne_zero fun e => ab (by rw [← p,← q,e])
  have left : Marked hit U (f 0) := p.symm ▸ ma
  have right : Marked hit U (f n) := q.symm ▸ mb
  have parity : n % 2 = 0 := even_length (l.number h len left right).toHyp
  refine ⟨f,n,l,?_,len,parity,left,right⟩
  rcases l.sub.ssubset_or_eq with small | eq
  · obtain ⟨z,hz,nz,jz,_⟩ := j.last small l.joined
    have az : a ≠ z := fun e => nz (mem_vertices.mpr ⟨0,len.le,p.trans e⟩)
    have bz : b ≠ z := fun e => nz (mem_vertices.mpr ⟨n,le_rfl,q.trans e⟩)
    exact (h.no_three j ha hb hz ma mb (privateEnds z hz jz) ab az bz).elim
  · exact eq

def Meets (hit : ι → ℕ → Prop) (F : Set ι) (T : Finset ℕ) : Prop :=
  ∀ i ∈ F, ∃ x ∈ T, hit i x

/-- Every inclusion-minimal connected subset meeting the chosen labels
is a singleton or an induced path of positive even length with private ends. -/
theorem Growth.minimal_path (h : Growth G U w hit r) (sub : T ⊆ U)
    (j : Joined G T) {F : Set ι} (m : Meets hit F T)
    (minimal : ∀ S ⊂ T, Joined G S → ¬ Meets hit F S) :
    T.card = 1 ∨ ∃ f n, Line G T f n ∧ vertices f n = T ∧ 0 < n ∧ n % 2 = 0 ∧
      Marked hit T (f 0) ∧ Marked hit T (f n) := by
  apply (h.restrict sub).path_of_noncut j
  intro v hv conn
  have bad := minimal _ (erase_ssubset hv) conn
  unfold Meets at bad
  push Not at bad
  obtain ⟨i,hi,miss⟩ := bad
  have unique (x) (hx : x ∈ T) (p : hit i x) : x = v :=
    by_contra fun ne => miss x (mem_erase.mpr ⟨ne,hx⟩) p
  obtain ⟨x,hx,p⟩ := m i hi
  exact ⟨i,unique x hx p ▸ p,unique⟩

end AHC.Path
