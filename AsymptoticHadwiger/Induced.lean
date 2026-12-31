import AsymptoticHadwiger.Extension

namespace AHC.Path
open Finset
variable {G : SimpleGraph ℕ} {S T : Finset ℕ} {x y n : ℕ} {f : ℕ → ℕ}

/-- A path numbered in traversal order, with no repeated vertices or chords. -/
structure Line (G : SimpleGraph ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (n : ℕ) : Prop where
  inside : ∀ i ≤ n, f i ∈ S
  inj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j
  adj : ∀ i ≤ n, ∀ j ≤ n, G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i

def vertices (f : ℕ → ℕ) (n : ℕ) := (range (n+1)).image f

theorem mem_vertices {v} : v ∈ vertices f n ↔ ∃ i ≤ n, f i = v := by
  simp [vertices]

def Proper (G : SimpleGraph ℕ) (S : Finset ℕ) (c : ℕ → Bool) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → G.Adj u v → c u ≠ c v

namespace Line
variable (h : Line G S f n)
include h

theorem sub : vertices f n ⊆ S := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_vertices.mp hv
  exact h.inside i hi

theorem initial {m : ℕ} (le : m ≤ n) : Line G S f m :=
  ⟨fun i hi => h.inside i (hi.trans le),
   fun i hi j hj => h.inj i (hi.trans le) j (hj.trans le),
   fun i hi j hj => h.adj i (hi.trans le) j (hj.trans le)⟩

theorem joined : Joined G (vertices f n) := by
  induction n with
  | zero => simpa [vertices] using Joined.single (G := G) (f 0)
  | succ n ih =>
    have prev := ih (h.initial (Nat.le_succ n))
    have e : vertices f (n+1) = insert (f (n+1)) (vertices f n) := by
      unfold vertices; rw [range_add_one, image_insert]
    rw [e]
    exact .add prev (mem_vertices.mpr ⟨n,le_rfl,rfl⟩)
      ((h.adj n (by omega) _ le_rfl).mpr (.inl rfl))

theorem colours : ∃ c, Proper G (vertices f n) c := by
  classical
  have idx (v : ℕ) : ∃ i, v ∈ vertices f n → i ≤ n ∧ f i = v := by
    by_cases m : v ∈ vertices f n
    · obtain ⟨i,hi,e⟩ := mem_vertices.mp m
      exact ⟨i,fun _ => ⟨hi,e⟩⟩
    · exact ⟨0,fun hn => (m hn).elim⟩
  choose i good using idx
  refine ⟨fun v => decide (i v % 2 = 0),?_⟩
  intro u hu v hv a
  obtain ⟨lu,eu⟩ := good u hu
  obtain ⟨lv,ev⟩ := good v hv
  have e := (h.adj _ lu _ lv).mp (by rwa [eu,ev])
  simp only [ne_eq,decide_eq_decide]
  omega

/-- If the new endpoint already occurs on the path, keep the corresponding
prefix. Otherwise append it after its earliest neighbour. -/
theorem extend (hy : y ∈ S) (edge : G.Adj (f n) y) :
    ∃ g m, Line G S g m ∧ g 0 = f 0 ∧ g m = y := by
  classical
  by_cases mem : y ∈ vertices f n
  · obtain ⟨i,hi,rfl⟩ := mem_vertices.mp mem
    exact ⟨_,_,h.initial hi,rfl,rfl⟩
  let A := (range (n+1)).filter fun i => G.Adj (f i) y
  have ne : A.Nonempty := ⟨n,mem_filter.mpr ⟨by simp,edge⟩⟩
  let k := A.min' ne
  obtain ⟨hk,ek⟩ := mem_filter.mp (show k ∈ A from min'_mem _ _)
  have kn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have only (i : ℕ) (hi : i ≤ k) : G.Adj (f i) y ↔ i = k := by
    refine ⟨fun a => le_antisymm hi (min'_le _ _ ?_),fun e => e.symm ▸ ek⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩
  have diff (i : ℕ) (hi : i ≤ k) : f i ≠ y :=
    fun e => mem (mem_vertices.mpr ⟨i,hi.trans kn,e⟩)
  let g (i : ℕ) := if i ≤ k then f i else y
  refine ⟨g,k+1,⟨?_,?_,?_⟩,by simp [g],by simp [g]⟩
  · intro i _
    unfold g
    split
    · exact h.inside _ (by omega)
    · exact hy
  · intro i hi j hj
    unfold g
    split_ifs with a b b
    · exact h.inj _ (by omega) _ (by omega)
    · exact fun e => (diff i a e).elim
    · exact fun e => (diff j b e.symm).elim
    · omega
  · intro i hi j hj
    unfold g
    split_ifs with a b b
    · exact h.adj _ (by omega) _ (by omega)
    · rw [only _ a]; omega
    · rw [SimpleGraph.adj_comm,only _ b]; omega
    · exact ⟨fun z => (G.irrefl z).elim,fun z => False.elim (by omega)⟩

end Line

theorem Joined.line (h : Joined G S) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ f n, Line G S f n ∧ f 0 = x ∧ f n = y := by
  apply h.spread (P := fun z => ∃ f n, Line G S f n ∧ f 0 = x ∧ f n = z) hx _ _ hy
  · refine ⟨fun _ => x,0,⟨fun _ _ => hx,by intros; omega,?_⟩,rfl,rfl⟩
    intro i hi j hj
    exact ⟨fun z => (G.irrefl z).elim,fun z => False.elim (by omega)⟩
  · rintro u _ v hv e ⟨f,n,p,start,rfl⟩
    obtain ⟨g,m,q,e',last⟩ := p.extend hv e
    exact ⟨_,_,q,e'.trans start,last⟩

theorem Joined.first (h : Joined G S) (hx : x ∈ S) {P : ℕ → Prop}
    (hit : ∃ y ∈ S, P y) :
    ∃ T ⊆ S, Joined G T ∧ x ∈ T ∧ (∃ c, Proper G T c) ∧
      ∃ y ∈ T, P y ∧ ∀ z ∈ T, P z → z = y := by
  classical
  obtain ⟨y,hy,py⟩ := hit
  obtain ⟨f,n,l,a,b⟩ := h.line hx hy
  let A := (range (n+1)).filter fun i => P (f i)
  have ne : A.Nonempty := ⟨n,mem_filter.mpr ⟨by simp,by rwa [b]⟩⟩
  let k := A.min' ne
  obtain ⟨hk,pk⟩ := mem_filter.mp (show k ∈ A from min'_mem _ _)
  have kn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have q := l.initial kn
  refine ⟨_,q.sub,q.joined,mem_vertices.mpr ⟨0,by omega,a⟩,q.colours,
    f k,mem_vertices.mpr ⟨k,le_rfl,rfl⟩,pk,?_⟩
  intro z hz pz
  obtain ⟨i,hi,rfl⟩ := mem_vertices.mp hz
  have low : k ≤ i := min'_le A i (mem_filter.mpr ⟨mem_range.mpr (by omega),pz⟩)
  rw [le_antisymm hi low]

end AHC.Path
