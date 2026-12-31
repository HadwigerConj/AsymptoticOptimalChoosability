import AsymptoticHadwiger.Anchor
namespace AHC.Path
open Finset
variable {ι : Type} {G : SimpleGraph ℕ} {U : Finset ℕ} {a i n : ℕ} {f : ℕ → ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ}

def beforeAt (f : ℕ → ℕ) (i : ℕ) := (range i).image f
def afterAt (f : ℕ → ℕ) (n i : ℕ) := (Ico (i+1) (n+1)).image f

namespace Line
variable (l : Line G U f n)
include l

theorem before_join (hi : i ≤ n) (p : 0 < i) : Joined G (beforeAt f i) := by
  obtain _ | i := i
  · omega
  exact (l.initial (by omega : i ≤ n)).joined

theorem after_join (hi : i < n) : Joined G (afterAt f n i) := by
  have aux (k) (lo : i+1 ≤ k) (high : k ≤ n) : Joined G (afterAt f k i) := by
    induction k,lo using Nat.le_induction with
    | base =>
      rw [afterAt,Nat.Ico_succ_singleton,image_singleton]
      exact .single _
    | succ k low ih =>
      rw [afterAt,Nat.Ico_succ_right_eq_insert_Ico (by omega : i+1 ≤ k+1),image_insert]
      exact .add (ih (by omega))
        (mem_image.mpr ⟨k,mem_Ico.mpr ⟨low,by omega⟩,rfl⟩)
        ((l.adj k (by omega) _ high).mpr (.inl rfl))
  exact aux n hi le_rfl

theorem split_at (eq : vertices f n = U) (hi : i ≤ n) :
    beforeAt f i ∪ afterAt f n i = U.erase (f i) ∧ Disjoint (beforeAt f i) (afterAt f n i) := by
  constructor
  · ext v
    rw [mem_union,mem_erase,← eq,mem_vertices]
    constructor
    · rintro (b|b)
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp b
        have := mem_range.mp hk
        exact ⟨fun e => by have := l.inj k (by omega) i hi e; omega, k,by omega,rfl⟩
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp b
        have := mem_Ico.mp hk
        exact ⟨fun e => by have := l.inj k (by omega) i hi e; omega, k,by omega,rfl⟩
    · rintro ⟨ne,k,hk,rfl⟩
      have diff : k ≠ i := fun e => ne (congrArg f e)
      rcases lt_or_gt_of_ne diff with h|h
      · exact .inl (mem_image.mpr ⟨k,mem_range.mpr h,rfl⟩)
      · exact .inr (mem_image.mpr ⟨k,mem_Ico.mpr ⟨h,by omega⟩,rfl⟩)
  · apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨j,m,rfl⟩ := mem_image.mp hv
    obtain ⟨k,u,e⟩ := mem_image.mp hv'
    have := mem_range.mp m
    have := mem_Ico.mp u
    have := l.inj k (by omega) j (by omega) e
    omega

/-- Deleting any position strictly between two attachments preserves
connectivity through the anchor. Such a position would be private. -/
theorem attachments_adjacent (eq : vertices f n = U) (h : Growth G U w hit r)
    (root : Rooted G U a hit) (left : Marked hit U (f 0)) (right : Marked hit U (f n))
    {u v : ℕ} (hu : u ≤ n) (hv : v ≤ n) (ne : u ≠ v)
    (au : G.Adj a (f u)) (av : G.Adj a (f v)) : G.Adj (f u) (f v) := by
  have close (b c) (bc : b < c) (cn : c ≤ n)
      (ab : G.Adj a (f b)) (ac : G.Adj a (f c)) : b+1 = c := by
    by_contra bad
    have lt : b+1 < n := by omega
    have p := Joined.add (l.before_join lt.le (by omega))
      (mem_image.mpr ⟨b,mem_range.mpr (by omega),rfl⟩) ab.symm
    have q := Joined.add (l.after_join lt)
      (mem_image.mpr ⟨c,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩) ac.symm
    have j := p.common q (mem_insert_self _ _) (mem_insert_self _ _)
    rw [insert_union,union_insert,insert_idem,(l.split_at eq lt.le).1] at j
    have m := root.required _ (l.inside _ lt.le) j
    have len : 0 < n := by omega
    have diff (u v) (hu : u ≤ n) (hv : v ≤ n) (ne : u ≠ v) : f u ≠ f v :=
      fun e => ne (l.inj u hu v hv e)
    exact h.no_three (show Joined G U by rw [← eq]; exact l.joined) (l.inside 0 len.le) (l.inside n le_rfl)
      (l.inside _ lt.le) left right m (diff _ _ len.le le_rfl (by omega))
      (diff _ _ len.le lt.le (by omega)) (diff _ _ le_rfl lt.le (by omega))
  apply (l.adj u hu v hv).mpr
  exact (lt_or_gt_of_ne ne).imp (fun k => close _ _ k hv au av) (fun k => close _ _ k hu av au)
end Line
end AHC.Path
