import AsymptoticHadwiger.ArrangeEnds
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
variable {N Z M Y H : Names} {pieces : Finset Names} {σ : ℕ → ℕ}
namespace Frame

def far (d : Data) (C O : Names) := C.filter fun x => ¬closeTo d.G O x

theorem partition (r : Frame p d z δ L C D B P κ f n)
    (lim : (⌈1/p.β⌉₊:ℝ) ≤ z^2) (inv : 1/p.β ≤ z) :
    ∃ Z pieces, Classes.Pieces p d z L (far d C (parity f n 1)) Z pieces := by
  obtain ⟨_,_,space,ext⟩ := r.space.space
  have h : far d C (parity f n 1) ⊆ C := filter_subset _ _
  have ix := r.dom.ix.restrict r.dom.sub
  obtain ⟨S,s,l,E,c,t⟩ := split_scale space.large ext space.nonneg space.rho space.rank inv
    r.space.tests (h.trans ix.inside)
  exact ⟨_,_,Classes.prune space.large ix h ((Nat.cast_le.mpr c).trans lim) c s l t⟩

theorem preselect (hd : 0 < δ) (hs : δ ≤ 1/100) (ht : 1 < (t:ℝ))
    (r : Frame (paperParams δ hd t ht) d (scale t) δ L C D B P κ f n)
    (count : pieces.card ≤ ⌈1/(paperParams δ hd t ht).β⌉₊)
    (many : (3:ℝ)^⌈7/δ^2⌉₊ * 2 ≤ scale t) :
    let p := paperParams δ hd t ht
    let z := scale t
    ∃ T g, ∃ free N : Names, Frame p d z δ L C D B T κ g n ∧ parity g n 1 = parity f n 1 ∧
      (∀ u ∈ ({g 0,g n} : Names), u ∉ free →
        z^400 < ((replacements d p.q (z^120) L (parity g n 1) u).card:ℝ)) ∧
      ∀ u ∈ ({g 0,g n} : Names), u ∈ free →
        PreparedEnd d p.q (z^120) L C T N u pieces ⌈7/δ^2⌉₊ := by
  intro p z
  obtain ⟨_,_,sp,ext⟩ := r.space.space
  obtain ⟨X,profiles,size⟩ := r.profiles
  have b : (pieces.card:ℝ) ≤ ⌈(t:ℝ)^(δ^2/25)⌉₊ := by
    have e : 1/p.β = (t:ℝ)^(δ^2/25) := by
      change 1 / (t:ℝ)^(-(δ^2/25)) = _
      rw [Real.rpow_neg (by positivity : 0 ≤ (t:ℝ)),one_div,inv_inv]
    rw [← e]
    exact Nat.cast_le.mpr count
  let N := held d z C κ P f n
  have table (u) (m : u ∈ P) := first_table sp hd hs ht ext r.space.setup.rules
    (r.space.setup.sub m) profiles P N b size many
  obtain ⟨Y,left,a⟩ := table _ (r.path.line.inside 0 (Nat.zero_le _))
  obtain ⟨Z,right,c⟩ := table _ (r.path.line.inside n le_rfl)
  obtain ⟨T,g,free,w⟩ := r.arrange rfl left right a c
  exact ⟨T,g,free,N,w⟩

end Frame
end
end AHC.State.Sample
