import AsymptoticHadwiger.Anchor
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


/-- A connected subset containing two distinct private vertices
retains every label met by the whole connected set. -/
theorem Growth.retains (g : Growth G U w hit r) (j : Joined G U)
    (aT : a ∈ T) (bT : b ∈ T) (ne : a ≠ b)
    (ma : Marked hit U a) (mb : Marked hit U b)
    (sub : T ⊆ U) (t : Joined G T) (m : Meets hit F U) : Meets hit F T := by
  intro i l
  by_contra! miss
  obtain ⟨S,s,c,k,_,x,u,seen,only⟩ := j.first (sub aT) (P:=hit i) (m i l)
  have z := union_subset sub s
  have mx : Marked hit (T ∪ S) x :=
    ⟨i,seen,fun v b e => only _ ((mem_union.mp b).resolve_left fun n => miss _ n e) e⟩
  exact (g.restrict z).no_three (t.common c aT k) (mem_union_left _ aT)
    (mem_union_left _ bT) (mem_union_right _ u) (ma.mono z) (mb.mono z) mx ne
    (fun e => miss _ aT (e.symm ▸ seen)) (fun e => miss _ bT (e.symm ▸ seen))

theorem Growth.detour_length (g : Growth G (insert z (insert y (D.erase a))) w hit r)
    (jd : Joined G (D.erase a)) (ba : b ∈ D.erase a)
    (out : z ∉ D) (yz : G.Adj y z)
    (mb : Marked hit (insert z (insert y (D.erase a))) b)
    (mz : Marked hit (insert z (insert y (D.erase a))) z)
    (meet : Meets hit F (insert z (insert y (D.erase a))))
    (mn : ∀ S ⊆ insert z (insert y D), Joined G S → Meets hit F S → D.card ≤ S.card)
    (sub : S ⊆ D.erase a) (bt : b ∈ S) (t : Joined G S)
    (sm : S.card + 2 < D.card) : ∀ u ∈ S, ¬G.Adj u y := by
  intro u l e
  have small := insert_subset_insert z (insert_subset_insert y sub)
  have a := g.retains (a:=b) (b:=z) ((jd.add (sub l) e).add (mem_insert_self _ _) yz)
    (mem_insert_of_mem (mem_insert_of_mem bt)) (mem_insert_self _ _)
    (fun h => out (h ▸ (mem_erase.mp ba).2)) mb mz small
    ((t.add l e).add (mem_insert_self _ _) yz) meet
  have n := mn _ (insert_subset_insert z (insert_subset_insert y
    (sub.trans (erase_subset _ _)))) ((t.add l e).add (mem_insert_self _ _) yz) a
  exact sm.not_ge (n.trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_insert_le _ _) 1)))
end
end AHC.Path
