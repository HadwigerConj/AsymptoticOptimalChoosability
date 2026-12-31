import AsymptoticHadwiger.Marking
namespace AHC.Matching
open Finset State
noncomputable section
variable {α : Type} {F : Finset α} {V : Names} {e : α → Names}
  {a w : α → ℝ} {q err : ℝ} {r : ℕ}

open Coin Real
variable {l τ : ℝ} {T : Names}
variable {L : ℝ} {S : Finset (α ⊕ ℕ)} {i : α}

def nextMass (e : α → Names) (a : α → ℝ) (τ : ℝ) (i : α) :=
  a i * exp ((((e i).card - 1 : ℕ) : ℝ) * τ)

def test (F : Finset α) (e : α → Names) (a : α → ℝ) (q τ : ℝ) (T : Names) :=
  survivors F (part e T) (portion e a q T) τ (removes e)

def bad (F : Finset α) (e : α → Names) (a : α → ℝ) (q τ L : ℝ) (i : α)
    (S : Finset (α ⊕ ℕ)) :=
  ∃ T ∈ (e i).powerset, T.Nonempty ∧ L < test F e a q τ T S

/- Remove just the edges containing a set which fails its test. -/
open scoped Classical
def live (F : Finset α) (e : α → Names) (a : α → ℝ) (q τ L : ℝ)
    (S : Finset (α ⊕ ℕ)) :=
  F.filter (fun i => avoid (hit (removes e) (e i)) S ∧ ¬bad F e a q τ L i S)

theorem mem_live : i ∈ live F e a q τ L S ↔
    i ∈ F ∧ avoid (hit (removes e) (e i)) S ∧ ¬bad F e a q τ L i S :=
  mem_filter

theorem live_sub : live F e a q τ L S ⊆ F := filter_subset _ _

theorem live_value (m : i ∈ live F e a q τ L S) (s : T ⊆ e i)
    (ne : T.Nonempty) (pq : 0 < q) :
    nextMass e a τ i = adjusted (part e T) (portion e a q T) τ i *
      flag (avoid (hit (removes e) (part e T i)) S) * price (q * exp τ) T := by
  have ok : avoid (hit (removes e) (part e T i)) S := by
    rintro j hj ⟨v,mv,hv⟩
    exact (mem_live.mp m).2.1 j hj ⟨v,(mem_sdiff.mp mv).1,hv⟩
  have c := card_pos.mpr ne
  have z := card_le_card s
  have eq : (e i).card - 1 = (part e T i).card + (T.card - 1) := by
    rw [part,card_sdiff_of_subset s]
    omega
  rw [flag_true ok,mul_one,nextMass,eq,Nat.cast_add,add_mul,exp_add,exp_nat_mul,exp_nat_mul,
    adjusted,exp_nat_mul,portion,if_pos s,price,price,mul_pow]
  field_simp

theorem Slack.next (h : Slack V F e a r q l) (pq : 0 < q) (nl : 0 ≤ l)
    (nL : 0 ≤ L) (S : Finset (α ⊕ ℕ)) :
    Slack V (live F e a q τ L S) e (nextMass e a τ) r (q * exp τ) L := by
  refine ⟨fun i m => mul_nonneg (h.nn _ (live_sub m)) (exp_pos _).le,
    fun i m => h.sub i (live_sub m),fun i m => h.rank i (live_sub m),?_⟩
  intro T ne
  by_cases b : ∃ i ∈ live F e a q τ L S, T ⊆ e i
  · obtain ⟨i,m,s⟩ := b
    have ok : test F e a q τ T S ≤ L :=
      le_of_not_gt fun gt => (mem_live.mp m).2.2 ⟨T,mem_powerset.mpr s,ne,gt⟩
    have nz : 0 ≤ price (q * exp τ) T := pow_nonneg (by positivity) _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ok nz)
    unfold test survivors
    rw [sum_mul]
    have nn := fun j (hj : j ∈ F) => mul_nonneg
      (mul_nonneg ((h.family pq nl ne).adjusted_nn τ j hj)
        (flag_nn (avoid (hit (removes e) (part e T j)) S))) nz
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show live F e a q τ L S ⊆ F from live_sub) (fun j hj _ => nn j hj))
    refine sum_le_sum fun j hj => ?_
    split
    · exact (live_value hj (by assumption) ne pq).le
    exact nn j (live_sub hj)
  have z : degree (live F e a q τ L S) e (nextMass e a τ) T = 0 :=
    sum_eq_zero fun i m => if_neg (fun s => b ⟨i,m,s⟩)
  rw [z]
  exact mul_nonneg nL (pow_nonneg (by positivity) _)
end
end AHC.Matching
