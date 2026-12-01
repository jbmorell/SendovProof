import Mathlib

/-!
# SendovProof: integral estimates, stage 1

This module formalizes the quartic integral in the polar estimate and the
odd-degree normalized left moment in the analytical incompatibility lemma.
The binomial bound is uniform in the integer exponent, not a finite check of
degrees.  This is a proof draft to be compiled with Lean/Mathlib v4.24.0.
-/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace SendovProof

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## The quartic polar integral -/

theorem affine_quartic_integral (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, (a + b * t)^4) =
      a^4 + 2*a^3*b + 2*a^2*b^2 + a*b^3 + b^4/5 := by
  let F : ℝ → ℝ := fun t =>
    a^4*t + (2*a^3*b)*t^2 + (2*a^2*b^2)*t^3 +
      (a*b^3)*t^4 + (b^4/5)*t^5
  have hd (t : ℝ) : HasDerivAt F ((a + b*t)^4) t := by
    have h : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    have h1 := h.const_mul (a^4)
    have h2 := (h.pow 2).const_mul (2*a^3*b)
    have h3 := (h.pow 3).const_mul (2*a^2*b^2)
    have h4 := (h.pow 4).const_mul (a*b^3)
    have h5 := (h.pow 5).const_mul (b^4/5)
    unfold F
    convert ((((h1.add h2).add h3).add h4).add h5) using 1 <;> first
      | ring
      | funext u; ring
  have hc : Continuous (fun t : ℝ => (a + b*t)^4) := by fun_prop
  have hi : (∫ t in (0 : ℝ)..1, (a + b*t)^4) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  rw [hi]
  dsimp [F]
  ring

/-- Exact quartic identity from the small-degree part of the manuscript. -/
theorem quartic_polar_identity (a : ℝ) :
    1 - (∫ t in (0 : ℝ)..1, (a + (1-a^2)*t)^4) =
      (1-a)^3/5 * (4 + 7*a + 3*a^2 - 3*a^3 - 2*a^4 + a^5) := by
  rw [affine_quartic_integral]
  ring

theorem quartic_polar_lt_one (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    (∫ t in (0 : ℝ)..1, (a + (1-a^2)*t)^4) < 1 := by
  have h1 : 0 < 1-a := sub_pos.mpr ha1
  have hpoly : 0 < (4 + 7*a + 3*a^2 - 3*a^3 - 2*a^4 + a^5 : ℝ) := by
    rw [show (4 + 7*a + 3*a^2 - 3*a^3 - 2*a^4 + a^5 : ℝ) =
      4 + 5*a + 3*a^2*(1-a) + 2*a*(1-a)*(1+a+a^2) + a^5 by ring]
    positivity
  have hpos : 0 < (1-a)^3/5 *
      (4 + 7*a + 3*a^2 - 3*a^3 - 2*a^4 + a^5) :=
    mul_pos (by positivity) hpoly
  linarith only [quartic_polar_identity a, hpos]

/-! ## Binomial weights and their first moment -/

def binWeight (N i : ℕ) (r : ℝ) : ℝ :=
  (N.choose i : ℝ) * r^i * (1-r)^(N-i)

private theorem binWeight_nonneg (N i : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ binWeight N i r := by
  have hδ : 0 ≤ 1-r := sub_nonneg.mpr hr1
  unfold binWeight
  positivity

theorem binWeight_sum (N : ℕ) (r : ℝ) :
    (∑ i ∈ Finset.range (N+1), binWeight N i r) = 1 := by
  calc
    _ = ∑ i ∈ Finset.range (N+1), r^i * (1-r)^(N-i) * (N.choose i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold binWeight
      ring
    _ = (r + (1-r))^N := (add_pow r (1-r) N).symm
    _ = 1 := by rw [show r+(1-r) = (1 : ℝ) by ring, one_pow]

def failureWeight (N i : ℕ) (r : ℝ) : ℝ :=
  (((N-i : ℕ) : ℝ) / (N : ℝ)) * binWeight N i r

private theorem failureWeight_nonneg (N i : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ failureWeight N i r := by
  unfold failureWeight
  exact mul_nonneg (by positivity) (binWeight_nonneg N i r hr0 hr1)

/-- The binomial first moment, divided by the number of trials. -/
theorem failureWeight_sum_succ (n : ℕ) (r : ℝ) :
    (∑ i ∈ Finset.range (n+2), failureWeight (n+1) i r) = 1-r := by
  rw [Finset.sum_range_succ (fun i => failureWeight (n+1) i r) (n+1)]
  have hlast : failureWeight (n+1) (n+1) r = 0 := by
    simp [failureWeight]
  rw [hlast, add_zero]
  calc
    _ = ∑ i ∈ Finset.range (n+1), (1-r) * binWeight n i r := by
      apply Finset.sum_congr rfl
      intro i hi
      have hile : i ≤ n := by
        have h := Finset.mem_range.mp hi
        omega
      have hchoose : (n.choose i : ℝ) * ((n+1 : ℕ) : ℝ) =
          ((n+1).choose i : ℝ) * ((n+1-i : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_mul_succ_eq n i
      have hnz : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcoeff : ((n+1-i : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ) *
          ((n+1).choose i : ℝ) = (n.choose i : ℝ) := by
        push_cast at hchoose
        field_simp [hnz] <;> push_cast <;> nlinarith only [hchoose]
      have hpow : (1-r)^(n+1-i) = (1-r)^(n-i) * (1-r) := by
        rw [show n+1-i = (n-i)+1 by omega, pow_succ]
      unfold failureWeight binWeight
      calc
        _ = ((((n+1-i : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) *
              ((n+1).choose i : ℝ)) * r^i * (1-r)^(n+1-i) := by ring
        _ = (1-r) * ((n.choose i : ℝ)*r^i*(1-r)^(n-i)) := by
          rw [hcoeff, hpow]
          ring
    _ = 1-r := by rw [← Finset.mul_sum, binWeight_sum, mul_one]

private theorem shift_two_sum_le (k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ Finset.range (k+1), f (i+2)) ≤
      ∑ i ∈ Finset.range (k+3), f i := by
  have hsum : 0 ≤ ∑ i ∈ Finset.range 2, f i :=
    Finset.sum_nonneg (fun i _ => hf i)
  calc
    _ = ∑ i ∈ Finset.range (k+1), f (2+i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_comm i 2]
    _ ≤ (∑ i ∈ Finset.range 2, f i) +
         ∑ i ∈ Finset.range (k+1), f (2+i) := by linarith only [hsum]
    _ = ∑ i ∈ Finset.range (k+3), f i := by
      have h := (Finset.sum_range_add f 2 (k+1)).symm
      simpa only [show 2+(k+1) = k+3 by omega] using h

private theorem choose_two_real (n : ℕ) (hn : 1 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ)*((n : ℝ)-1)/2 := by
  have h : (n.choose 2 : ℝ)*2 = (n.choose 1 : ℝ)*((n-1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right, Nat.cast_sub hn, Nat.cast_one] at h
  nlinarith only [h]

private theorem choose_three_real (n : ℕ) (hn : 2 ≤ n) :
    (n.choose 3 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)/6 := by
  have h : (n.choose 3 : ℝ)*3 = (n.choose 2 : ℝ)*((n-2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n 2
  rw [Nat.cast_sub hn, choose_two_real n (by omega)] at h
  norm_num at h
  nlinarith only [h]

/-! ## The exceptional binomial term

The manuscript bounds this term by maximizing a one-variable polynomial.
Here we use an equivalent elementary binomial argument: the three weights
at indices 1, 2, 3 satisfy W₂ ≤ W₁ + W₃.  The algebraic identity below
establishes this by completing the square.
-/

theorem quadratic_binomial_term_le_one (k : ℕ) (r : ℝ)
    (hk : 2 ≤ k) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (k : ℝ)*((k : ℝ)+1)*r^2*(1-r)^(k-1) ≤ 1 := by
  have hδ : 0 ≤ 1-r := sub_nonneg.mpr hr1
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : binWeight (k+1) 1 r = ((k : ℝ)+1)*r*(1-r)^k := by
    simp [binWeight]
  have h2 : binWeight (k+1) 2 r =
      ((k : ℝ)+1)*(k : ℝ)/2*r^2*(1-r)^(k-1) := by
    unfold binWeight
    rw [choose_two_real (k+1) (by omega), show k+1-2 = k-1 by omega]
    push_cast <;> ring
  have h3 : binWeight (k+1) 3 r =
      ((k : ℝ)+1)*(k : ℝ)*((k : ℝ)-1)/6*r^3*(1-r)^(k-2) := by
    unfold binWeight
    rw [choose_three_real (k+1) (by omega), show k+1-3 = k-2 by omega]
    push_cast <;> ring
  have hpow1 : (1-r)^(k-1) = (1-r)^(k-2)*(1-r) := by
    rw [← pow_succ, show k-2+1 = k-1 by omega]
  have hpow2 : (1-r)^k = (1-r)^(k-2)*(1-r)^2 := by
    rw [← pow_add, show k-2+2 = k by omega]
  have hcoef : 0 ≤ (k : ℝ)*(5*(k : ℝ)-8)/48 := by
    exact div_nonneg (mul_nonneg (by positivity) (by linarith only [hkR])) (by norm_num)
  have hbracket : 0 ≤ (1-r)^2 - (k : ℝ)/2*r*(1-r) +
      (k : ℝ)*((k : ℝ)-1)/6*r^2 := by
    rw [show (1-r)^2 - (k : ℝ)/2*r*(1-r) + (k : ℝ)*((k : ℝ)-1)/6*r^2 =
      ((1-r)-(k : ℝ)*r/4)^2 + ((k : ℝ)*(5*(k : ℝ)-8)/48)*r^2 by ring]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hcoef (sq_nonneg _))
  have hdiff : 0 ≤ binWeight (k+1) 1 r + binWeight (k+1) 3 r -
      binWeight (k+1) 2 r := by
    calc
      0 ≤ (((k : ℝ)+1)*r*(1-r)^(k-2)) *
          ((1-r)^2 - (k : ℝ)/2*r*(1-r) + (k : ℝ)*((k : ℝ)-1)/6*r^2) :=
        mul_nonneg (by positivity) hbracket
      _ = _ := by
        rw [h1, h2, h3, hpow1, hpow2]
        ring
  have hsub : Finset.range 4 ⊆ Finset.range (k+2) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  have hs : (∑ i ∈ Finset.range 4, binWeight (k+1) i r) ≤
        ∑ i ∈ Finset.range (k+2), binWeight (k+1) i r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => binWeight_nonneg (k+1) i r hr0 hr1)
  rw [binWeight_sum (k+1) r] at hs
  have hsum4 : binWeight (k+1) 0 r + binWeight (k+1) 1 r +
        binWeight (k+1) 2 r + binWeight (k+1) 3 r ≤ 1 := by
    simpa [Finset.sum_range_succ] using hs
  have hz := binWeight_nonneg (k+1) 0 r hr0 hr1
  have hw2 : 2*binWeight (k+1) 2 r ≤ 1 := by
    linarith only [hdiff, hsum4, hz]
  rw [h2] at hw2
  nlinarith only [hw2]

/-! ## Exact normalized binomial integral -/

private theorem unit_integral_nat_pow (j : ℕ) :
    (∫ y in (0 : ℝ)..1, y^j) = 1/((j : ℝ)+1) := by
  first
  | simpa [zero_pow, Nat.succ_ne_zero] using (integral_pow (a := (0 : ℝ)) (b := 1) j)
  | simpa [zero_pow, Nat.succ_ne_zero] using
      (intervalIntegral.integral_pow (a := (0 : ℝ)) (b := 1) j)

theorem weighted_monomial_integral (i : ℕ) :
    (∫ y in (0 : ℝ)..1, (1-y)*y^(2*i)) =
      1/((2*(i : ℝ)+1)*(2*(i : ℝ)+2)) := by
  have hfun : (fun y : ℝ => (1-y)*y^(2*i)) =
      fun y : ℝ => y^(2*i) - y^(2*i+1) := by
    funext y
    rw [pow_succ]
    ring
  have hf : IntervalIntegrable (fun y : ℝ => y^(2*i)) volume 0 1 :=
    (show Continuous (fun y : ℝ => y^(2*i)) by fun_prop).intervalIntegrable 0 1
  have hg : IntervalIntegrable (fun y : ℝ => y^(2*i+1)) volume 0 1 :=
    (show Continuous (fun y : ℝ => y^(2*i+1)) by fun_prop).intervalIntegrable 0 1
  rw [hfun, intervalIntegral.integral_sub hf hg,
      unit_integral_nat_pow, unit_integral_nat_pow]
  push_cast
  have h1 : 2*(i : ℝ)+1 ≠ 0 := by positivity
  have h2 : 2*(i : ℝ)+2 ≠ 0 := by positivity
  have h2' : 2*(i : ℝ)+1+1 ≠ 0 := by positivity
  field_simp [h1, h2, h2'] <;> ring

theorem weighted_binomial_integral (k : ℕ) (r : ℝ) :
    (∫ y in (0 : ℝ)..1, (1-y)*((1-r)+r*y^2)^k) =
      ∑ i ∈ Finset.range (k+1),
        binWeight k i r/((2*(i : ℝ)+1)*(2*(i : ℝ)+2)) := by
  have hfun : (fun y : ℝ => (1-y)*((1-r)+r*y^2)^k) =
      fun y : ℝ => ∑ i ∈ Finset.range (k+1),
        binWeight k i r * ((1-y)*y^(2*i)) := by
    funext y
    rw [add_comm (1-r) (r*y^2), add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold binWeight
    rw [mul_pow, ← pow_mul y 2 i]
    ring
  have hf : ∀ i ∈ Finset.range (k+1), IntervalIntegrable
      (fun y : ℝ => binWeight k i r * ((1-y)*y^(2*i))) volume 0 1 := by
    intro i _
    exact (show Continuous (fun y : ℝ => binWeight k i r * ((1-y)*y^(2*i)))
      by fun_prop).intervalIntegrable 0 1
  calc
    _ = ∑ i ∈ Finset.range (k+1),
        ∫ y in (0 : ℝ)..1, binWeight k i r * ((1-y)*y^(2*i)) := by
      rw [hfun]
      first
      | exact intervalIntegral.integral_finset_sum hf
      | exact intervalIntegral.integral_finsetSum hf
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_const_mul, weighted_monomial_integral]
      ring

/-! ## Reindexing the odd moment -/

private theorem choose_step (n i : ℕ) (hi : i ≤ n) :
    ((n+1).choose (i+1) : ℝ)*((i : ℝ)+1) =
      (n.choose i : ℝ)*((n : ℝ)+1) := by
  have h1 : ((n+1).choose (i+1) : ℝ) =
      (n.choose i : ℝ) + (n.choose (i+1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ n i
  have h2 : (n.choose (i+1) : ℝ)*((i : ℝ)+1) =
      (n.choose i : ℝ)*((n-i : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  rw [Nat.cast_sub hi] at h2
  rw [h1]
  nlinarith only [h2]

private theorem choose_shift_two (k i : ℕ) (hi : i ≤ k) :
    ((k+2).choose (i+2) : ℝ)*((i : ℝ)+1)*((i : ℝ)+2) =
      (k.choose i : ℝ)*((k : ℝ)+1)*((k : ℝ)+2) := by
  have h1 := choose_step k i hi
  have h2 := choose_step (k+1) (i+1) (by omega)
  push_cast at h2
  have h2' : ((k+2).choose (i+2) : ℝ)*((i : ℝ)+2) =
      ((k+1).choose (i+1) : ℝ)*((k : ℝ)+2) := by nlinarith only [h2]
  calc
    _ = (((k+2).choose (i+2) : ℝ)*((i : ℝ)+2))*((i : ℝ)+1) := by ring
    _ = (((k+1).choose (i+1) : ℝ)*((k : ℝ)+2))*((i : ℝ)+1) := by rw [h2']
    _ = (((k+1).choose (i+1) : ℝ)*((i : ℝ)+1))*((k : ℝ)+2) := by ring
    _ = _ := by rw [h1]

def oddFactor (k i : ℕ) : ℝ :=
  ((2*(k : ℝ)+1)*((i : ℝ)+2))/((2*(i : ℝ)+1)*((k : ℝ)+2))

private theorem odd_coefficient_eq (k i : ℕ) (hi : i ≤ k) :
    (2*(k : ℝ)+1)*(2*(k : ℝ)+2)*(k.choose i : ℝ)/
        ((2*(i : ℝ)+1)*(2*(i : ℝ)+2)) =
      oddFactor k i * ((k+2).choose (i+2) : ℝ) := by
  have hd1 : (i : ℝ)+1 ≠ 0 := by positivity
  have hd2 : (k : ℝ)+2 ≠ 0 := by positivity
  have hd3 : 2*(i : ℝ)+1 ≠ 0 := by positivity
  have hd4 : 2*(i : ℝ)+2 ≠ 0 := by positivity
  have hr : (k.choose i : ℝ)*((k : ℝ)+1)/((i : ℝ)+1) =
      ((k+2).choose (i+2) : ℝ)*((i : ℝ)+2)/((k : ℝ)+2) := by
    field_simp [hd1, hd2] <;> nlinarith only [choose_shift_two k i hi]
  calc
    _ = ((2*(k : ℝ)+1)/(2*(i : ℝ)+1)) *
        ((k.choose i : ℝ)*((k : ℝ)+1)/((i : ℝ)+1)) := by
      field_simp [hd1, hd3, hd4] <;> ring
    _ = ((2*(k : ℝ)+1)/(2*(i : ℝ)+1)) *
        (((k+2).choose (i+2) : ℝ)*((i : ℝ)+2)/((k : ℝ)+2)) := by rw [hr]
    _ = _ := by
      unfold oddFactor
      field_simp [hd2, hd3] <;> ring

private theorem oddFactor_expansion (k i : ℕ) :
    oddFactor k i = 1 + 3*((k : ℝ)-(i : ℝ))/
      ((2*(i : ℝ)+1)*((k : ℝ)+2)) := by
  unfold oddFactor
  have h1 : 2*(i : ℝ)+1 ≠ 0 := by positivity
  have h2 : (k : ℝ)+2 ≠ 0 := by positivity
  field_simp [h1, h2] <;> ring

private theorem oddFactor_le (k i : ℕ) (hi : i ≤ k) :
    oddFactor k i ≤ 1 + ((k : ℝ)-(i : ℝ))/((k : ℝ)+2) +
      (if i = 0 then 2*(k : ℝ)/((k : ℝ)+2) else 0) := by
  rw [oddFactor_expansion]
  have hd : (k : ℝ)+2 ≠ 0 := by positivity
  by_cases h0 : i = 0
  · rw [if_pos h0, h0]
    apply le_of_eq
    norm_num <;> field_simp [hd] <;> ring
  · simp only [if_neg h0, add_zero]
    have hiN : 1 ≤ i := by omega
    have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hiN
    have hki : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi
    have hnum : 3*((k : ℝ)-(i : ℝ)) ≤
        (2*(i : ℝ)+1)*((k : ℝ)-(i : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hiR]) (sub_nonneg.mpr hki)
    have hden : 0 < (2*(i : ℝ)+1)*((k : ℝ)+2) := by positivity
    have hden1 : 2*(i : ℝ)+1 ≠ 0 := by positivity
    have hfrac : 3*((k : ℝ)-(i : ℝ))/((2*(i : ℝ)+1)*((k : ℝ)+2)) ≤
        ((k : ℝ)-(i : ℝ))/((k : ℝ)+2) := by
      calc
        _ ≤ ((2*(i : ℝ)+1)*((k : ℝ)-(i : ℝ)))/
            ((2*(i : ℝ)+1)*((k : ℝ)+2)) :=
          div_le_div_of_nonneg_right hnum hden.le
        _ = _ := by field_simp [hd, hden1] <;> ring
    exact add_le_add_left hfrac 1

/-- `r L_(2k+1)` written after the substitution `y = 1-v/x`. -/
def oddNormalizedMoment (k : ℕ) (r : ℝ) : ℝ :=
  r^2*(2*(k : ℝ)+1)*(2*(k : ℝ)+2) *
    (∫ y in (0 : ℝ)..1, (1-y)*((1-r)+r*y^2)^k)

theorem oddNormalizedMoment_eq (k : ℕ) (r : ℝ) :
    oddNormalizedMoment k r =
      ∑ i ∈ Finset.range (k+1), oddFactor k i * binWeight (k+2) (i+2) r := by
  unfold oddNormalizedMoment
  rw [weighted_binomial_integral, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hile : i ≤ k := by
    have h := Finset.mem_range.mp hi
    omega
  calc
    _ = ((2*(k : ℝ)+1)*(2*(k : ℝ)+2)*(k.choose i : ℝ)/
          ((2*(i : ℝ)+1)*(2*(i : ℝ)+2))) * (r^(i+2)*(1-r)^(k-i)) := by
      unfold binWeight
      rw [pow_add r i 2]
      ring
    _ = _ := by
      rw [odd_coefficient_eq k i hile]
      unfold binWeight
      rw [show k+2-(i+2) = k-i by omega]
      ring

/-- Uniform odd-degree bound, for every `k ≥ 2` and `0 ≤ r ≤ 1`. -/
theorem oddNormalizedMoment_le (k : ℕ) (r : ℝ)
    (hk : 2 ≤ k) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    oddNormalizedMoment k r ≤ 1 + 2*(1-r) := by
  rw [oddNormalizedMoment_eq]
  let W : ℕ → ℝ := fun i => binWeight (k+2) i r
  let V : ℕ → ℝ := fun i => failureWeight (k+2) i r
  let extra : ℕ → ℝ := fun i =>
    (if i = 0 then 2*(k : ℝ)/((k : ℝ)+2) else 0) * W (i+2)
  have hwn : ∀ i, 0 ≤ W i := fun i => binWeight_nonneg (k+2) i r hr0 hr1
  have hvn : ∀ i, 0 ≤ V i := fun i => failureWeight_nonneg (k+2) i r hr0 hr1
  have hws : (∑ i ∈ Finset.range (k+3), W i) = 1 := binWeight_sum (k+2) r
  have hvs : (∑ i ∈ Finset.range (k+3), V i) = 1-r := failureWeight_sum_succ (k+1) r
  have hw : (∑ i ∈ Finset.range (k+1), W (i+2)) ≤ 1 := by
    have h := shift_two_sum_le k W hwn
    rw [hws] at h
    exact h
  have hv : (∑ i ∈ Finset.range (k+1), V (i+2)) ≤ 1-r := by
    have h := shift_two_sum_le k V hvn
    rw [hvs] at h
    exact h
  have he : (∑ i ∈ Finset.range (k+1), extra i) =
      (2*(k : ℝ)/((k : ℝ)+2)) * W 2 := by
    classical
    have h0 : (0 : ℕ) ∈ Finset.range (k+1) := by simp
    have hothers : ∀ i ∈ Finset.range (k+1), i ≠ 0 → extra i = 0 := by
      intro i _ hi
      simp [extra, hi]
    calc
      _ = extra 0 := Finset.sum_eq_single 0 hothers (fun h => (h h0).elim)
      _ = _ := by simp [extra]
  have hExtra : (2*(k : ℝ)/((k : ℝ)+2)) * W 2 =
      (k : ℝ)*((k : ℝ)+1)*r^2*(1-r)^k := by
    dsimp [W, binWeight]
    rw [choose_two_real (k+2) (by omega), show k+2-2 = k by omega]
    push_cast
    have hd : (k : ℝ)+2 ≠ 0 := by positivity
    field_simp [hd] <;> ring
  have hδ : 0 ≤ 1-r := sub_nonneg.mpr hr1
  have hpow : (1-r)^k = (1-r)^(k-1)*(1-r) := by
    rw [← pow_succ, show k-1+1 = k by omega]
  have heBound : (2*(k : ℝ)/((k : ℝ)+2)) * W 2 ≤ 1-r := by
    rw [hExtra, hpow]
    calc
      _ = ((k : ℝ)*((k : ℝ)+1)*r^2*(1-r)^(k-1))*(1-r) := by ring
      _ ≤ 1*(1-r) := mul_le_mul_of_nonneg_right
        (quadratic_binomial_term_le_one k r hk hr0 hr1) hδ
      _ = _ := by ring
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      oddFactor k i * W (i+2) ≤ W (i+2) + V (i+2) + extra i := by
    have hile : i ≤ k := by
      have h := Finset.mem_range.mp hi
      omega
    have hV : V (i+2) = ((k : ℝ)-(i : ℝ))/((k : ℝ)+2)*W (i+2) := by
      dsimp [V, W, failureWeight]
      rw [show k+2-(i+2) = k-i by omega, Nat.cast_sub hile]
      push_cast <;> norm_num
    calc
      _ ≤ (1 + ((k : ℝ)-(i : ℝ))/((k : ℝ)+2) +
          (if i=0 then 2*(k : ℝ)/((k : ℝ)+2) else 0))*W (i+2) :=
        mul_le_mul_of_nonneg_right (oddFactor_le k i hile) (hwn (i+2))
      _ = _ := by rw [hV]; dsimp [extra]; ring
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (W (i+2) + V (i+2) + extra i) := by
      exact Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (k+1), W (i+2)) +
        (∑ i ∈ Finset.range (k+1), V (i+2)) +
        (2*(k : ℝ)/((k : ℝ)+2))*W 2 := by
      simp only [Finset.sum_add_distrib, he]
    _ ≤ 1+2*(1-r) := by linarith only [hw, hv, heBound]

/-! ## Statement in the original coordinates -/

theorem left_integral_substitution (k : ℕ) (x : ℝ) :
    (∫ v in (0 : ℝ)..x, v*((1-x^2)+(x-v)^2)^k) =
      x^2*(∫ y in (0 : ℝ)..1, (1-y)*((1-x^2)+x^2*y^2)^k) := by
  let f : ℝ → ℝ := fun v => v*((1-x^2)+(x-v)^2)^k
  have hsub : (∫ v in (0 : ℝ)..x, f v) =
      x*(∫ y in (0 : ℝ)..1, f (x-x*y)) := by
    simpa [smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_sub_mul (a := (0 : ℝ)) (b := 1) f x x).symm
  have hf : (fun y : ℝ => f (x-x*y)) =
      fun y : ℝ => x*((1-y)*((1-x^2)+x^2*y^2)^k) := by
    funext y
    dsimp [f]
    rw [show x-(x-x*y)=x*y by ring, mul_pow, show x-x*y=x*(1-y) by ring]
    ring
  rw [hf, intervalIntegral.integral_const_mul] at hsub
  change (∫ v in (0 : ℝ)..x, f v) = _
  rw [hsub]
  ring

/-- The paper's bound `r L_j ≤ 1 + 2δ` for odd `j = 2k+1 ≥ 5`. -/
theorem odd_left_integral_le (k : ℕ) (x : ℝ) (hk : 2 ≤ k)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x^2 * ((2*(k : ℝ)+1)*(2*(k : ℝ)+2) *
      (∫ v in (0 : ℝ)..x, v*((1-x^2)+(x-v)^2)^k)) ≤
      1 + 2*(1-x^2) := by
  have hr0 : 0 ≤ x^2 := sq_nonneg x
  have hr1 : x^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1+x by linarith)]
  calc
    _ = oddNormalizedMoment k (x^2) := by
      unfold oddNormalizedMoment
      rw [left_integral_substitution]
      ring
    _ ≤ _ := oddNormalizedMoment_le k (x^2) hk hr0 hr1

end SendovProof

#print axioms SendovProof.quartic_polar_lt_one
#print axioms SendovProof.odd_left_integral_le
