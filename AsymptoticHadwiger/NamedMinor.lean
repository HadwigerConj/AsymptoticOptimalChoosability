import AsymptoticHadwiger.ImageCost
import AsymptoticHadwiger.Extension
import AsymptoticHadwiger.Minors

namespace AHC.State
open Finset AHC.Path

/-- A minor of F on the live names D. Every branch set lies in the
original finite vertex set U and contains the name of its vertex. -/
structure Named (F : SimpleGraph ℕ) (U : Names) (G : SimpleGraph ℕ) (D : Names) where
  b : ℕ → Names
  sub : ∀ i ∈ D, b i ⊆ U
  name : ∀ i ∈ D, i ∈ b i
  connected : ∀ i ∈ D, Joined F (b i)
  separate : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (b i) (b j)
  edges : ∀ i ∈ D, ∀ j ∈ D, G.Adj i j → ∃ x ∈ b i, ∃ y ∈ b j, F.Adj x y

variable {F G H : SimpleGraph ℕ} {U D S T : Names} {a t : ℕ}

theorem Named.lift_joined (m : Named F U G D) (sub : S ⊆ D) (j : Joined G S) :
    Joined F (S.biUnion m.b) := by
  induction j with
  | single x => simpa using m.connected x (sub (mem_singleton_self _))
  | @add A v x _ hx e ih =>
    have s := (subset_insert v A).trans sub
    have p := sub (mem_insert_self _ _)
    obtain ⟨u,hu,w,hw,adj⟩ := m.edges x (s hx) v p e
    rw [biUnion_insert,union_comm]
    exact (ih s).union_edge (m.connected _ p) (mem_biUnion.mpr ⟨x,hx,hu⟩) hw adj

def Named.comp (m : Named F U G D) (n : Named G D H S) : Named F U H S where
  b i := (n.b i).biUnion m.b
  sub i hi := by
    intro v hv
    obtain ⟨j,hj,x⟩ := mem_biUnion.mp hv
    exact m.sub _ (n.sub i hi hj) x
  name i hi := mem_biUnion.mpr ⟨i,n.name i hi,m.name i (n.sub i hi (n.name i hi))⟩
  connected i hi := m.lift_joined (n.sub _ hi) (n.connected _ hi)
  separate i hi j hj ne := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,hx,xv⟩ := mem_biUnion.mp hv
    obtain ⟨y,hy,yv⟩ := mem_biUnion.mp hw
    have xy : x ≠ y := fun e => disjoint_left.mp (n.separate _ hi _ hj ne) hx (e.symm ▸ hy)
    exact disjoint_left.mp (m.separate _ (n.sub _ hi hx) _ (n.sub _ hj hy) xy) xv yv
  edges i hi j hj e := by
    obtain ⟨x,hx,y,hy,xy⟩ := n.edges _ hi _ hj e
    obtain ⟨v,hv,w,hw,vw⟩ := m.edges _ (n.sub _ hi hx) _ (n.sub _ hj hy) xy
    exact ⟨v,mem_biUnion.mpr ⟨x,hx,hv⟩,w,mem_biUnion.mpr ⟨y,hy,hw⟩,vw⟩

theorem Named.clique_bound (m : Named F U G D) (minor : HadAtMost F t)
    (sub : S ⊆ D) (cl : G.IsClique ↑S) : S.card ≤ t := by
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have inj : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp f.injective
  have inside (i) := sub (f i).property
  apply minor
  exact {
    branch := fun i => ↑(m.b (f i))
    connected := fun i => joined_iff.mp (m.connected _ (inside i))
    disjoint := fun i j ne => Finset.disjoint_coe.mpr
      (m.separate _ (inside i) _ (inside j) (inj.ne ne))
    touch := fun i j ne => m.edges _ (inside i) _ (inside j)
      (cl (f i).property (f j).property (inj.ne ne)) }

def bag (a : ℕ) (S : Names) (v : ℕ) := if v = a then S else ({v} : Names)

def shrink (G : SimpleGraph ℕ) (a : ℕ) (S : Names) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ∃ x ∈ bag a S u, ∃ y ∈ bag a S v, G.Adj x y
  symm := by
    constructor
    rintro i j ⟨ne,x,hx,y,hy,e⟩
    exact ⟨ne.symm,y,hy,x,hx,e.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem in_bag (ha : a ∈ S) (v : ℕ) : v ∈ bag a S v := by
  by_cases m : v = a <;> simp [bag,m,ha]

theorem shrink_edge (ha : a ∈ S) {x y} (e : G.Adj x y) : (shrink G a S).Adj x y :=
  ⟨e.ne,x,in_bag ha x,y,in_bag ha y,e⟩

theorem shrink_label (ha : a ∈ S) {x y} (hx : x ∈ S) (ne : a ≠ y) (e : G.Adj x y) :
    (shrink G a S).Adj a y :=
  ⟨ne,x,by simpa [bag] using hx,y,in_bag ha y,e⟩

def shrink_minor (ha : a ∈ S) (sub : S ⊆ D) (j : Joined G S)
    (outside : ∀ v ∈ T, v ≠ a → v ∈ D ∧ v ∉ S) :
    Named G D (shrink G a S) T where
  b := bag a S
  sub v hv := by
    by_cases m : v = a
    · simpa [bag,m] using sub
    · simpa [bag,m] using (outside _ hv m).1
  name v _ := in_bag ha v
  connected v _ := by
    by_cases m : v = a
    · simpa [bag,m] using j
    · simpa [bag,m] using Joined.single (G := G) v
  separate v hv w hw ne := by
    by_cases b : v = a
    · have c := ne.symm.trans_eq b
      simp [bag,b,c,(outside w hw c).2]
    by_cases c : w = a
    · simp [bag,b,c,(outside v hv b).2]
    simp [bag,b,c,ne]
  edges _ _ _ _ e := e.2

end AHC.State
