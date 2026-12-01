import Mathlib

/-! # Installation smoke tests (not a verification of the Sendov paper). -/

example : (24 : ℚ) / 5 + 1 / 2 + 1 / 10 = 27 / 5 := by
  norm_num

example (a : ℂ) : (Polynomial.X - Polynomial.C a).eval a = 0 := by
  simp
