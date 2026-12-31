import AsymptoticHadwiger.ContactData
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {l : ℕ}
namespace ContactData
variable (a : ContactData p d z δ L C P W J k f n x i h q u l)
include a

theorem previous (r : PrivateAt L P (f 0) j) (v) (m : v ∈ W) : ¬L j v := by
  intro t
  have path := a.comp.setup.first
  have eq := r.2 _ (path.line.inside n le_rfl) (a.prefixLe v m j t)
  exact (Nat.ne_of_gt path.len) (path.line.inj _ le_rfl _ (Nat.zero_le _) eq)

theorem fixed_off (s : EndSpace p d z δ L C P J k f n)
    (rep : j ∈ J) (r : PrivateAt L P (f 0) j)
    (sub : T ⊆ insert u W) (base : W ⊆ T) (con : Joined d.G T)
    (avoid : ¬AHC.Path.contact L T j) :
    ∀ t ∈ insert x (P.erase (f n)), ∀ v ∈ T, ¬d.G.Adj t v := by
  let c : Comparison p d (z^120) δ L C P (insert x P ∪ insert u W) J k f n x i j :=
    {a.comp with rep := rep, start := r}
  have small : FinalSample p d (z^120) L P (insert x P ∪ insert u W) T J (f n) x i j q := by
    obtain ⟨y,v,h⟩ := a.edge
    obtain ⟨t,b,e⟩ := a.sees
    refine ⟨sub.trans subset_union_right,con,a.dis.symm.mono_right sub,⟨y,base v,h⟩,
      ?_,avoid,a.rep,a.priv,⟨t,base b,e⟩,a.absent,fun _ m => a.good _ (sub m)⟩
    rintro ⟨w,m,l⟩
    exact a.miss ⟨w,sub m,l⟩
  obtain ⟨F,U,_,vld⟩ := s.space
  have off := (c.entrance small).separate (c.growth s.tests vld s.room)
  intro t m v b e
  apply off t _ ⟨v,b,e⟩
  rcases mem_insert.mp m with rfl|r
  · exact mem_insert_of_mem (mem_insert_self _ _)
  by_cases eq : t = f 0
  · exact mem_insert.mpr (.inl eq)
  obtain ⟨ne,p⟩ := mem_erase.mp r
  exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ne,mem_erase.mpr ⟨eq,p⟩⟩))

theorem prefix_off (s : EndSpace p d z δ L C P J k f n) :
    ∀ t ∈ insert x (P.erase (f n)), ∀ v ∈ W, ¬d.G.Adj t v := by
  apply a.fixed_off s a.comp.rep a.comp.start (subset_insert _ _) Subset.rfl a.con
  rintro ⟨v,m,h⟩
  exact a.previous a.comp.start v m h

theorem new_incomparable (s : EndSpace p d z δ L C P J k f n) :
    ¬d.G.Adj (f n) u ∧ ¬d.G.Adj x u := by
  obtain ⟨F,U,_,vld⟩ := s.space
  have g := a.comp.growth s.tests vld s.room
  have y := mem_union_right (insert x P) (mem_insert_self u W)
  have b := a.comp.setup.first.line.inside n le_rfl
  have no : ¬L i u := fun t => a.miss ⟨_,mem_insert_self _ _,t⟩
  have diff (v) (m : v ∈ insert x P) (pos : L i v) (neg : ¬L l v) :=
    g.different_profiles (mem_union_left _ m) y
      (i:=⟨i,Set.mem_insert _ _⟩) (k:=⟨l,Set.mem_insert_of_mem i a.newRep⟩)
      pos no a.newHit neg
  exact ⟨diff _ (mem_insert_of_mem b) a.comp.priv.1 a.newMiss,
    diff x (mem_insert_self _ _) a.comp.sees (fun t => a.newMiss (a.comp.inc _ t))⟩

end ContactData
end
end AHC.State.Sample
