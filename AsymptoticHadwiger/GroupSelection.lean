import AsymptoticHadwiger.SearchFamily
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical


variable {p : Plan} {d : Stage} {I J : Names} {a b : ℕ} {F : Finset (Roots p.S p.t)}

variable {Q : ℕ → Bundle} {j : ↥p.S}


namespace Family
variable {e : Stage} {H : Finset (Roots p.S p.t)} {C : Bundle}

/-- Replace the group indexed by a, allowing a fresh index. -/
theorem replace (f : Family p d F Q) (labels : e.A = insert a d.A)
    (old : ∀ b ∈ d.A, (Q b).Valid p e H b)
    (add : C.Valid p e H a) (own : a ∈ C.roots)
    (away : ∀ b ∈ d.A, b ≠ a → Disjoint (Q b).all C.all)
    (touch : ∀ b ∈ d.A, b ≠ a → (Q b).edge p.G C) :
    Family p e H (Function.update Q a C) := by
  constructor
  · intro b m
    rw [labels] at m
    by_cases eq : b = a
    · subst b; simpa using add
    rw [Function.update_of_ne eq]
    exact old _ ((mem_insert.mp m).resolve_left eq)
  · intro b m
    rw [labels] at m
    by_cases eq : b = a
    · subst b; simpa using own
    rw [Function.update_of_ne eq]
    exact f.own _ ((mem_insert.mp m).resolve_left eq)
  · intro b m i k ne
    rw [labels] at m k
    by_cases eq : b = a
    · subst b
      rw [Function.update_self,Function.update_of_ne ne.symm]
      exact (away _ ((mem_insert.mp k).resolve_left ne.symm) ne.symm).symm
    have b0 := (mem_insert.mp m).resolve_left eq
    rw [Function.update_of_ne eq]
    by_cases z : i = a
    · subst i; rw [Function.update_self]; exact away _ b0 eq
    rw [Function.update_of_ne z]
    exact f.apart _ b0 _ ((mem_insert.mp k).resolve_left z) ne
  intro b m i k ne
  rw [labels] at m k
  by_cases eq : b = a
  · subst b
    rw [Function.update_self,Function.update_of_ne ne.symm]
    exact Bundle.edge_symm (touch _ ((mem_insert.mp k).resolve_left ne.symm) ne.symm)
  have b0 := (mem_insert.mp m).resolve_left eq
  rw [Function.update_of_ne eq]
  by_cases z : i = a
  · subst i; rw [Function.update_self]; exact touch _ b0 eq
  rw [Function.update_of_ne z]
  exact f.touch _ b0 _ ((mem_insert.mp k).resolve_left z) ne

theorem replace_mass (p : Plan) (A : Names) (Q : ℕ → Bundle) (a : ℕ) (C : Bundle) :
    mass p (insert a A) (Function.update Q a C) =
      (∑ v ∈ C.block, p.w v) + mass p (A.erase a) Q := by
  have ins : insert a A = insert a (A.erase a) := by
    ext x
    simp only [mem_insert,mem_erase]
    tauto
  rw [mass,ins,sum_insert (notMem_erase _ _),Function.update_self]
  congr 1
  exact sum_congr rfl fun b m => by rw [Function.update_of_ne (mem_erase.mp m).1]

theorem enlarge (f : Family p d F Q) (h : p.Sound) (ok : d.Valid p)
    (next : Sum.inl j ∈ F) (sub : J ⊆ d.W)
    (add : (Bundle.piece j.val J).Valid p (Stage.select p d a J) (F.erase (Sum.inl j)) a)
    (dest : (a ∈ d.A ∧ ¬(Q a).edge p.G (Bundle.piece j.val J)) ∨
       (a = j.val ∧ a ∉ d.A ∧ ∀ b ∈ d.A, (Q b).edge p.G (Bundle.piece j.val J))) :
    ∃ Q', Family p (Stage.select p d a J) (F.erase (Sum.inl j)) Q' ∧
      mass p (insert a d.A) Q' = mass p d.A Q + ∑ v ∈ J, p.w v := by
  have old := f.retain (j:=j) h ok sub a
  have fresh (b) (k : b ∈ d.A) := (f.valid b k).fresh h ok next sub
  rcases dest with ⟨m,no⟩|⟨rfl,free,edges⟩
  · have c := (old a m).join add rfl (fresh a m) no
    refine ⟨_,f.replace rfl old c (mem_union_left _ (f.own a m)) ?_ ?_,?_⟩
    · intro b k n
      rw [Bundle.all_join]
      exact disjoint_union_right.mpr ⟨f.apart b k a m n,fresh b k⟩
    · intro b k n
      obtain ⟨x,u,y,v,e⟩ := f.touch b k a m n
      exact ⟨x,u,y,by rw [Bundle.all_join]; exact mem_union_left _ v,e⟩
    have ds : Disjoint (Q a).block J := (f.valid a m).free.symm.mono_right sub
    have eq : mass p d.A Q = (∑ v ∈ (Q a).block, p.w v) + mass p (d.A.erase a) Q :=
      (add_sum_erase _ _ m).symm
    rw [replace_mass,eq]
    simp only [Bundle.join,Bundle.piece,sum_union ds]
    ring
  refine ⟨_,f.replace rfl old add (mem_singleton_self _) (fun b m _ => fresh b m)
    (fun b m _ => edges b m),?_⟩
  rw [replace_mass,erase_eq_of_notMem free,add_comm]
  rfl
end Family
end
end AHC.Earlier
