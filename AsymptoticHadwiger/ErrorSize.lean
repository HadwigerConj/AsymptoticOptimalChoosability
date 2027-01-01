import AsymptoticHadwiger.ErrorEstimates

/-! Bounds on parameters in the transfer. A positive quantity of size n
and its reciprocal are both at most H^n. We take H one exponential below
log log t, so even products of these bounds fit below log log t. -/
namespace AHC.Quantitative
open Real
noncomputable section

structure Size (H a : ℝ) (n : ℕ) : Prop where
  base : 10^30 ≤ H
  pos : 0 < a
  upper : a ≤ H^n
  lower : 1/a ≤ H^n

namespace Size
variable {H a b : ℝ} {n m : ℕ}

theorem one (s : Size H a n) : 1 ≤ H := by linarith only [s.base]

theorem of_unit (h : 10^30 ≤ H) (p : 1 ≤ a) (q : a ≤ H) : Size H a 1 :=
  ⟨h,zero_lt_one.trans_le p,by simpa using q,by
    rw [pow_one]; exact (div_le_self zero_le_one p).trans (p.trans q)⟩

theorem const (h : 10^30 ≤ H) (p : 1 ≤ a) (q : a ≤ 10^30) : Size H a 1 :=
  of_unit h p (q.trans h)

theorem mono (s : Size H a n) (le : n ≤ m) : Size H a m :=
  ⟨s.base,s.pos,s.upper.trans (pow_le_pow_right₀ s.one le),
    s.lower.trans (pow_le_pow_right₀ s.one le)⟩

theorem recip (s : Size H a n) : Size H (1/a) n :=
  ⟨s.base,one_div_pos.mpr s.pos,s.lower,by rw [one_div_one_div]; exact s.upper⟩

theorem mul (s : Size H a n) (r : Size H b m) : Size H (a*b) (n+m) := by
  have pa := s.pos
  have pb := r.pos
  have h := s.one
  refine ⟨s.base,mul_pos pa pb,?_,?_⟩
  · rw [pow_add]
    exact mul_le_mul s.upper r.upper pb.le (by positivity)
  · rw [pow_add,← one_div_mul_one_div]
    exact mul_le_mul s.lower r.lower (by positivity) (by positivity)

theorem div (s : Size H a n) (r : Size H b m) : Size H (a/b) (n+m) := by
  simpa only [div_eq_mul_inv,one_mul] using s.mul r.recip

theorem pow (s : Size H a n) (k : ℕ) : Size H (a^k) (n*k) := by
  have pa := s.pos
  refine ⟨s.base,pow_pos pa _,?_,?_⟩
  · rw [pow_mul]; exact pow_le_pow_left₀ pa.le s.upper k
  · rw [pow_mul,← one_div_pow]; exact pow_le_pow_left₀ (by positivity) s.lower k

theorem add (s : Size H a n) (r : Size H b m) : Size H (a+b) (n+m+1) := by
  have h := s.one
  have p := s.pos
  have q := r.pos
  have l := s.mono (Nat.le_add_right n m)
  have u := r.mono (Nat.le_add_left m n)
  refine ⟨s.base,add_pos p q,?_,?_⟩
  · rw [pow_succ]
    linarith only [l.upper,u.upper,mul_le_mul_of_nonneg_left
      (show 2 ≤ H by linarith only [s.base]) (by positivity : 0 ≤ H^(n+m))]
  · exact (one_div_le_one_div_of_le p (le_add_of_nonneg_right q.le)).trans
      (l.mono (Nat.le_succ _)).lower

theorem ceil (s : Size H a n) : Size H (⌈a⌉₊:ℝ) (n+1) := by
  have p := s.pos
  have q := p.trans_le (Nat.le_ceil a)
  have h := s.one
  refine ⟨s.base,q,?_,?_⟩
  · refine (Nat.ceil_lt_add_one p.le).le.trans ?_
    rw [pow_succ]
    linarith only [s.upper,one_le_pow₀ (n:=n) h,mul_le_mul_of_nonneg_left
      (show 2 ≤ H by linarith only [s.base]) (by positivity : 0 ≤ H^n)]
  · exact (one_div_le_one_div_of_le p (Nat.le_ceil a)).trans (s.mono (Nat.le_succ _)).lower

theorem minimum (s : Size H a n) (r : Size H b m) : Size H (min a b) (n+m) := by
  rcases le_total a b with e|e
  · rw [min_eq_left e]; exact s.mono (Nat.le_add_right _ _)
  · rw [min_eq_right e]; exact r.mono (Nat.le_add_left _ _)

theorem between (s : Size H a n) (r : Size H b m) {c : ℝ} (l : a ≤ c) (u : c ≤ b) :
    Size H c (n+m) :=
  ⟨s.base,s.pos.trans_le l,u.trans (r.mono (Nat.le_add_left _ _)).upper,
    (one_div_le_one_div_of_le s.pos l).trans (s.mono (Nat.le_add_right _ _)).lower⟩

end Size

structure Budget (H : ℝ) (t : ℕ) : Prop where
  base : 10^30 ≤ H
  time : 1 < (t:ℝ)
  room : H^1000000 ≤ log (log t)

def capital (x : ℝ) := tower 3 (x^1000)

theorem budget {x : ℝ} {t : ℕ} (hx : (10:ℝ)^30 ≤ x)
    (ht : tower 6 (x^1000) ≤ (t:ℝ)) : Budget (capital x) t := by
  have a : 1 ≤ x := by linarith
  have b : (10:ℝ)^30 ≤ tower 2 (x^1000) :=
    hx.trans ((le_self_pow₀ a (by decide)).trans (bottom _ _))
  have c : (10:ℝ)^30 ≤ capital x := b.trans ((height _) (by decide : 2 ≤ 3))
  have p : 0 < capital x := by linarith
  refine ⟨c,lt_of_lt_of_le (show 1 < capital x by linarith)
    (((height _) (by decide : 3 ≤ 6)).trans ht),?_⟩
  apply le_trans _ (loglog_large ht)
  change capital x ^ (1000000:ℕ) ≤ exp (capital x)
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  unfold capital
  rw [tower_step,log_exp]
  have z : 1200 ≤ tower 2 (x^1000) := by linarith
  norm_num
  refine le_trans ?_ (exp_four z)
  have d := pow_le_pow_right₀ (by linarith : 1 ≤ tower 2 (x^1000)) (by decide : 2 ≤ 4)
  nlinarith only [d,mul_le_mul_of_nonneg_right (show 100000 ≤ tower 2 (x^1000) by linarith)
    (by linarith : 0 ≤ tower 2 (x^1000))]

end
end AHC.Quantitative
