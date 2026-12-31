import AsymptoticHadwiger.HitFamily
import AsymptoticHadwiger.Anchor
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}

open AHC.Path
variable {C : Names} {G : SimpleGraph ℕ}

def Dominates (G : SimpleGraph ℕ) (W S : Names) := ∀ v ∈ W, ∃ i ∈ S, G.Adj i v

def Robust (G : SimpleGraph ℕ) (W : Names) (b : ℝ) :=
  ∀ A : Names, (A.card:ℝ) ≤ b → Joined G (W \ A) ∧
    ∀ i ∈ W, ∃ x ∈ W \ A, G.Adj i x

/-- In the graph outside the forbidden choices, some vertex touching the
connected part either meets the rest of the sample or has a neighbour
meeting the rest. -/
theorem bridge (j : Joined G W) (dom : Dominates G W S)
    (adj : ∀ i ∈ S, ∃ x ∈ W, G.Adj i x)
    (left : (S ∩ C).Nonempty) (right : (S \ C).Nonempty) :
    ∃ x ∈ W, ∃ v ∈ W, ∃ i ∈ C, ∃ u ∈ S \ C,
      G.Adj i x ∧ (x = v ∨ G.Adj x v) ∧ G.Adj u v := by
  obtain ⟨i,mi⟩ := left
  obtain ⟨u,mu⟩ := right
  obtain ⟨x,mx,ex⟩ := adj i (mem_inter.mp mi).1
  obtain ⟨v,mv,ev⟩ := adj u (mem_sdiff.mp mu).1
  let P (x : ℕ) := ∃ i ∈ C, G.Adj i x
  by_contra no
  have st : ∀ x ∈ W, ∀ v ∈ W, G.Adj x v → P x → P v := by
    rintro x hx v hv e ⟨i,t,a⟩
    obtain ⟨z,m,g⟩ := dom v hv
    by_cases b : z ∈ C
    · exact ⟨z,b,g⟩
    exact False.elim (no ⟨x,hx,v,hv,i,t,z,mem_sdiff.mpr ⟨m,b⟩,a,Or.inr e,g⟩)
  obtain ⟨k,m,f⟩ := j.spread (P := P) mx ⟨i,(mem_inter.mp mi).2,ex⟩ st mv
  exact no ⟨v,mv,v,mv,k,m,u,mu,f,Or.inl rfl,ev⟩

theorem Availability.bridge (h : Availability d q y a b k)
    (s : S ⊆ W) (c : C ⊆ W) (sub : W ⊆ d.O)
    (r : Robust d.G W b) (dom : Dominates d.G W S)
    (initial : Ready d q y a 1 (B ∪ (S ∪ C))) (small : (B ∪ (S ∪ C)).card ≤ k)
    (jc : Joined d.G C) (left : (S ∩ C).Nonempty) (right : (S \ C).Nonempty) :
    ∃ P ⊆ W, C ⊆ P ∧ Joined d.G P ∧ (S \ P).card < (S \ C).card ∧
      (S ∪ P).card ≤ (S ∪ C).card + 2 ∧ Ready d q y a 1 (B ∪ (S ∪ P)) ∧
      (Disjoint B C → Disjoint B S → Disjoint B P) := by
  have z := r _ (h.bound _ initial small)
  obtain ⟨x,hx,v,hv,i,mi,u,mu,ix,e,uv⟩ := Sample.bridge z.1
    (fun j m => dom j (mem_sdiff.mp m).1) (fun j m => z.2 j (s m)) left right
  have xw := (mem_sdiff.mp hx).1
  have vw := (mem_sdiff.mp hv).1
  have xn := (mem_sdiff.mp hx).2
  have vn := (mem_sdiff.mp hv).2
  let P := insert u (insert v (insert x C))
  refine ⟨P,insert_subset (s (mem_sdiff.mp mu).1) (insert_subset vw (insert_subset xw c)),
    fun _ m => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem m)),?_,?_,?_,?_,?_⟩
  · have t := AHC.Path.Joined.add jc mi ix
    apply AHC.Path.Joined.add _ (mem_insert_self v _) uv.symm
    rcases e with rfl|e
    · simpa using t
    exact .add t (mem_insert_self _ _) e
  · apply card_lt_card
    refine ⟨?_,fun f => (mem_sdiff.mp (f mu)).2 (mem_insert_self _ _)⟩
    intro j m
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun b => (mem_sdiff.mp m).2
      (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem b)))⟩
  · have w := (mem_sdiff.mp mu).1
    rw [show S ∪ P = insert v (insert x (S ∪ C)) by ext j; simp [P]; grind]
    have k₁ := card_insert_le v (insert x (S ∪ C))
    have k₂ := card_insert_le x (S ∪ C)
    exact k₁.trans (Nat.succ_le_succ k₂)
  · have w := (mem_sdiff.mp mu).1
    rw [show S ∪ P = insert v (insert x (S ∪ C)) by ext j; simp [P]; grind,
      union_insert,union_insert]
    rcases e with rfl|e
    · simpa using initial.add h.nq h.ny le_rfl (sub xw) xn
    exact initial.pair h.nq h.ny le_rfl (sub vw) vn (sub xw) xn e.symm
  · intro bc bs
    have bx : x ∉ B := fun m => fresh xn (mem_union_left _ m)
    have bv : v ∉ B := fun m => fresh vn (mem_union_left _ m)
    have bu := disjoint_right.mp bs (mem_sdiff.mp mu).1
    simp [P,disjoint_insert_right,bc,bx,bv,bu]
end
end AHC.State.Sample
