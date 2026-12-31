import AsymptoticHadwiger.PartialEndPair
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
variable (r : Frame p d z δ L C D B P κ f n)
include r

theorem new_mates (a : Near p d z L C P f n x) (v : ℕ) :
    ∃ u h, EndMates p d (z^120) L C P (f 0) x x u h ∧ u ≠ v ∧ h ≠ v := by
  obtain ⟨_,_,sp,ext⟩ := r.space.space
  obtain ⟨X,c,l,m⟩ := r.mates _ (r.space.setup.sub (r.path.line.inside 0 (Nat.zero_le _)))
  obtain ⟨Y,e,k,g⟩ := r.mates _ a.1
  have loss : (({v} : Names).card:ℝ) ≤ z^800 := by
    simpa only [card_singleton,Nat.cast_one] using
      one_le_pow₀ (show 1 ≤ z by linarith only [sp.large]) (n:=800)
  have bound (j : ℕ) (h : j ≤ P.card+3) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans r.space.few
  have i := card_insert_le x P
  obtain ⟨u,w,no,left⟩ := sp.additional ext a.2.2.1 (bound _ (by omega)) c
    r.space.setup.rules.sub l loss
  have t := card_insert_le u (insert x P)
  obtain ⟨h,q,away,right⟩ := sp.additional ext left.sample (bound _ (by omega)) e
    r.space.setup.rules.sub k loss
  exact ⟨u,h,⟨left,right,(m _ w).1,(g _ q).1,(m _ w).2.1,(g _ q).2.1,
    (m _ w).2.2,(g _ q).2.2⟩,mt mem_singleton.mpr no,mt mem_singleton.mpr away⟩

theorem new_full (a : Near p d z L C P f n x) (full : CoversAt L P (f n) x)
    (mates : EndMates p d (z^120) L C P (f 0) x x u h) :
    ∀ i ∈ d.A, ∃ t ∈ insert h (insert u (insert x (P.erase (f n)))), d.G.Adj t i := by
  have s := r.space.setup
  have le := r.profile a.1 a.2.1 a.2.2.1 ⟨full,a.2.2.2.2⟩
  intro i m
  by_cases seen : ∃ t ∈ P, d.G.Adj t i
  · obtain ⟨t,q,e⟩ := seen
    by_cases eq : t = f n
    · have l := le i (eq ▸ s.rules.sees _ (s.sub q) i m e)
      by_cases hit : d.G.Adj x i
      · exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),hit⟩
      have bad : x ∈ exceptional d p.q (z^120) i :=
        by_contra fun no => hit (s.rules.actual _ a.1 _ l no)
      exact ⟨_,mem_insert_self _ _,s.rules.actual _ mates.right.inside _ (mates.seesB _ l)
        (avoids mates.right.safe m ⟨x,mem_insert_of_mem (mem_insert_self _ _),bad⟩)⟩
    exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨eq,q⟩))),e⟩
  push Not at seen
  have miss : i ∈ misses d P := ⟨m,seen⟩
  obtain ⟨t,q,l,_⟩ := r.path.private_miss miss
  rcases mem_insert.mp q with rfl|b
  · exact ⟨_,mem_insert_of_mem (mem_insert_self _ _),
      mates.left.actual s.rules r.path (subset_insert _ _) miss (mates.seesA _ l)⟩
  obtain rfl := mem_singleton.mp b
  exact ⟨_,mem_insert_self _ _,mates.right.actual s.rules r.path
    ((subset_insert _ _).trans (subset_insert _ _)) miss (mates.seesB _ (le _ l))⟩

end Frame
end
end AHC.State.Sample
