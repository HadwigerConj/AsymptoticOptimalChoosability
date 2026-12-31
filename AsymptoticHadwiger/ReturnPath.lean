import AsymptoticHadwiger.ReturnConflict
import AsymptoticHadwiger.LineEnds
import AsymptoticHadwiger.ChooseEnd
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


theorem Growth.short_path (g : Growth G T w hit r)
    (j : Joined G T) (meet : Meets hit F T)
    (minimal : ∀ V ⊂ T, Joined G V → ¬Meets hit F V) (zt : z ∈ T) :
    (T.card:ℝ) < (1+r)/(r-1) ∧
    (T = {z} ∨ Joined G T ∧ (∃ c, Proper G T c) ∧
      ∃ y ∈ T, z ≠ y ∧ Marked hit T y ∧ Joined G (T.erase y)) := by
  rcases g.minimal_path Subset.rfl j meet minimal with one|⟨f,n,l,eq,len,_,a,b⟩
  · have pos : 0 < r-1 := sub_pos.mpr g.factor
    refine ⟨by rw [one,Nat.cast_one,lt_div_iff₀ pos]; linarith, .inl ?_⟩
    obtain ⟨u,rfl⟩ := card_eq_one.mp one
    rw [mem_singleton.mp zt]
  have small : (T.card:ℝ) < (1+r)/(r-1) := by
    have num : T.card ≤ n+1 := by
      rw [← eq,vertices]
      exact card_image_le.trans (card_range _).le
    exact (Nat.cast_le.mpr num).trans_lt (by
      push_cast
      exact (l.number g len a b).length_bound)
  obtain ⟨ends,_,_⟩ := l.ends eq len g a b
  refine ⟨small,.inr ⟨j,eq ▸ l.colours,?_⟩⟩
  by_cases h : z = f 0
  · exact ⟨_,ends.right.1,h.symm ▸ ends.diff,b,ends.right.delete j⟩
  exact ⟨_,ends.left.1,h,a,ends.left.delete j⟩

/-- A connected region that meets all the prescribed labels also
contains a short path meeting them. The vertex z is forced by i. -/
theorem Growth.return_path (g : Growth G U w hit r)
    (j : Joined G U) (meet : Meets hit F U) (m : i ∈ F) (priv : PrivateAt hit U z i) :
    ∃ T ⊆ U, z ∈ T ∧ Joined G T ∧ Meets hit F T ∧ (T.card:ℝ) < (1+r)/(r-1) ∧
    (T = {z} ∨ Joined G T ∧ (∃ c, Proper G T c) ∧
      ∃ y ∈ T, z ≠ y ∧ Marked hit T y ∧ Joined G (T.erase y)) := by
  classical
  let A := U.powerset.filter fun S => Joined G S ∧ Meets hit F S
  have test (V) : V ∈ A ↔ V ⊆ U ∧ Joined G V ∧ Meets hit F V := by simp [A]
  obtain ⟨T,h,lo⟩ := exists_min_image A Finset.card ⟨U,(test _).mpr ⟨Subset.rfl,j,meet⟩⟩
  obtain ⟨s,t,e⟩ := (test _).mp h
  obtain ⟨x,l,k⟩ := e _ m
  have zt : z ∈ T := priv.2 x (s l) k ▸ l
  refine ⟨T,s,zt,t,e,(g.restrict s).short_path t e ?_ zt⟩
  intro V sub v u
  exact (card_lt_card sub).not_ge (lo V ((test _).mpr ⟨sub.1.trans s,v,u⟩))
end
end AHC.Path
