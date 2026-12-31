import AsymptoticHadwiger.LocalLayers

namespace AHC.Local.Layers
open Finset
variable {b c : ℕ → Finset ℕ} {a i j k l m u : ℕ}

theorem same_cuts (e : ∀ x < k, b x = c x) : cuts b k = cuts c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cuts,cuts,e k (Nat.lt_succ_self _),ih fun x h => e x (by omega)]

theorem same_layer (e : ∀ x ≤ k, b x = c x) : layer b k = layer c k := by
  rw [layer,layer,e k le_rfl,same_cuts fun x h => e x h.le]

theorem flat (s : l ≤ k) (h : ∀ x, l ≤ x → x < k → i ≤ layer b x) :
    cuts b k i = cuts b l i := by
  induction k, s using Nat.le_induction with
  | base => rfl
  | succ k le ih =>
    rw [next,if_neg (not_lt.mpr (h k le (by omega))),ih (fun x hx l => h x hx (by omega))]

/-- A separator contributes clusters only in the same interval between
lower layers as the vertex's anchor. -/
structure Active (b : ℕ → Finset ℕ) (a k j : ℕ) : Prop where
  mem : j ∈ b k
  same : cuts b a (layer b k) = cuts b k (layer b k)
  low : cuts b k (layer b k) ≤ j

theorem Active.lower (h : Active b a k j) (g : Active b a l u)
    (e : layer b k = layer b l) : cuts b l (layer b l) ≤ j := by
  rw [← g.same,← e,h.same]
  exact h.low

theorem active_of_min (hl : l ≤ k) (hk : k ≤ m)
    (minim : ∀ x, l ≤ x → x ≤ m → layer b k ≤ layer b x)
    (same : ∀ x ≤ m, b x = c x) (lo : l ≤ a) (hi : a ≤ m)
    (mem : j ∈ c k) (jlo : l ≤ j) : Active c a k j := by
  have h (x) (p : l ≤ x) (q : x ≤ m) : cuts c x (layer c k) = cuts c l (layer c k) := by
    apply flat p
    intro y w z
    rw [← same_layer (b := b) (fun u h => same u (h.trans hk)),
        ← same_layer (b := b) (fun u h => same u (h.trans (z.le.trans q)))]
    exact minim y w (z.le.trans q)
  exact ⟨mem,(h a lo hi).trans (h k hl hk).symm,(h k hl hk).le.trans
    ((bound _ _ _).trans jlo)⟩

theorem select (b : ℕ → Finset ℕ) (le : l ≤ m) :
    ∃ k, l ≤ k ∧ k ≤ m ∧ ∀ x, l ≤ x → x ≤ m → layer b k ≤ layer b x := by
  obtain ⟨k,w,g⟩ := exists_min_image (Icc l m) (layer b) ⟨l,mem_Icc.mpr ⟨le_rfl,le⟩⟩
  exact ⟨k,(mem_Icc.mp w).1,(mem_Icc.mp w).2,fun x p q => g x (mem_Icc.mpr ⟨p,q⟩)⟩
end AHC.Local.Layers
