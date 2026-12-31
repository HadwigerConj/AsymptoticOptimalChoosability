import AsymptoticHadwiger.ProfileChoice

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

def endProfile (L : ℕ → ℕ → Prop) (P : Names) (b v : ℕ) : Set ℕ :=
  {j | PrivateAt L P b j ∧ L j v}

theorem compare_at_end (path : FirstPath d p.q y L P f n (rounded p d) (1+δ))
    (g : Growth d.G (insert x (insert v P)) (rounded p d) L (p.L-1))
    (ex : reaches d.G x (parity f n 1)) (ev : reaches d.G v (parity f n 1))
    (hx : ¬SharesAt L P (f 0) x) (hv : ¬SharesAt L P (f 0) v) :
    endProfile L P (f n) x ⊆ endProfile L P (f n) v ∨
    endProfile L P (f n) v ⊆ endProfile L P (f n) x := by
  by_contra! bad
  obtain ⟨j,⟨a,l⟩,no⟩ := Set.not_subset.mp bad.1
  obtain ⟨i,⟨b,r⟩,miss⟩ := Set.not_subset.mp bad.2
  have jv : ¬L j v := fun f => no ⟨a,f⟩
  have ix : ¬L i x := fun f => miss ⟨b,f⟩
  have xv : x ≠ v := fun eq => jv (eq ▸ l)
  obtain ⟨ends,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  let T := P.erase (f n)
  let Q := insert x (insert v T)
  have con : Joined d.G Q := by
    obtain ⟨u,h,e⟩ := ev
    obtain ⟨w,m,t⟩ := ex
    exact ((ends.right.delete ends.joined).add (path.odd_inside.1 h) e.symm).add
      (mem_insert_of_mem (path.odd_inside.1 m)) t.symm
  obtain ⟨k,ka,only⟩ := path.left
  have pr : PrivateAt L P (f 0) k := ⟨ka,only⟩
  have xa : x ≠ f 0 := fun eq => hx ⟨k,pr,eq.symm ▸ ka⟩
  have va : v ≠ f 0 := fun eq => hv ⟨k,pr,eq.symm ▸ ka⟩
  have ma : Marked L Q (f 0) := by
    refine ⟨k,ka,?_⟩
    intro u m h
    have t := (mem_insert.mp m).resolve_left fun eq => hx ⟨_,pr,eq ▸ h⟩
    have uP := (mem_insert.mp t).resolve_left fun eq => hv ⟨_,pr,eq ▸ h⟩
    exact only _ (mem_erase.mp uP).2 h
  have mx : Marked L Q x :=
    ⟨j,l,fun u m h => (mem_insert.mp m).resolve_right (fun t => a.off_end jv u t h)⟩
  have mv : Marked L Q v := by
    unfold Q
    rw [insert_comm]
    exact ⟨i,r,fun u m h => (mem_insert.mp m).resolve_right (fun t => b.off_end ix u t h)⟩
  have sub : Q ⊆ insert x (insert v P) :=
    insert_subset_insert x (insert_subset_insert v (erase_subset _ _))
  exact (g.restrict sub).no_three con (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self _ _))
    (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ends.diff,ends.left.1⟩)))
    mx mv ma xv xa va

end
end AHC.State.Sample
