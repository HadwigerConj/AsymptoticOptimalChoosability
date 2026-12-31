import AsymptoticHadwiger.Gains
import Mathlib.Tactic.NormNum

namespace AHC
variable {r A G H l g M ω P X Y : ℝ}

/-- The bounds used in the two-vertex argument of Section 8. -/
structure SubstituteBounds (r A G H l g M ω P : ℝ) : Prop where
  factor : 1 < r
  pos : 0 < A
  slack : 0 < l
  gain : 0 < G
  first : H + 2*l < G
  large : A < G+P
  max_lt : g < A
  half : A+l < 2*g
  odd : A+r*ω < 2*r*g
  neighbour : (1+r)*A < (1+r)*g+r^2*M

namespace SubstituteBounds
variable (s : SubstituteBounds r A G H l g M ω P)
include s

theorem covers (z : G < X) (miss : r*X < H+l) : False := by
  have hp := s.gain.trans z
  linarith only [s.first,s.slack,z,miss,lt_mul_of_one_lt_left hp s.factor]

theorem pair (y : g < Y) (bound : r*(X+Y)+g < (1+r)*A) :
    X < r*M ∧ X < r*A := by
  have hr := s.factor
  have pos := s.pos
  have rp : 0 < r := by linarith
  have gy : 0 < g := by linarith only [s.half,s.slack,pos]
  have low : A < g+r*Y := by
    linarith only [s.half,s.slack,y,lt_mul_of_one_lt_left (gy.trans y) hr]
  constructor
  · apply lt_of_mul_lt_mul_left _ rp.le
    linarith only [s.neighbour,bound,mul_lt_mul_of_pos_left y rp]
  apply lt_of_mul_lt_mul_left _ rp.le
  linarith only [bound,low,mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left pos hr) rp]

theorem touching (x : g < X) (y : g < Y) (bound : r*(X+Y)+G+P < (1+r)*A) :
    False := by
  have h : A < X+Y := by linarith only [x,y,s.half,s.slack]
  have rp : 0 < r := lt_trans zero_lt_one s.factor
  linarith only [s.large,bound,mul_lt_mul_of_pos_left h rp]

theorem odd_test (x : g < X) (y : g < Y) (bound : r*(X+Y) < A+r*ω) : False := by
  have rp : 0 < r := lt_trans zero_lt_one s.factor
  linarith only [s.odd,bound,mul_lt_mul_of_pos_left (add_lt_add x y) rp]

end SubstituteBounds
end AHC
