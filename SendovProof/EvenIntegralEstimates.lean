import SendovProof.IntegralEstimates

/-!
# SendovProof: even degrees and the uniform left integral

This module uses the already checked odd-degree moment inequality.
It interpolates the *excess* over the normalization at r = 1.
The interpolation is written as a weighted AM-GM inequality for the
integral densities; its coefficient is exactly the factor C_m in the
manuscript.  No division by the excess moments is needed.
-/

open MeasureTheory

noncomputable section

namespace SendovProof

set_option autoImplicit false
set_option maxHeartbeats 2000000

def momentExponent (m : ℝ) : ℝ := (m-1)/2

def momentFactor (m : ℝ) : ℝ := m*(m+1)

def evenFactor (m : ℝ) : ℝ := Real.sqrt ((m^2-1)/(m^2-4))

def momentQuad (r y : ℝ) : ℝ := (1-r)+r*y^2

private theorem factor_nonneg (m : ℝ) (hm : 0 ≤ m) : 0 ≤ momentFactor m := by
  unfold momentFactor
  exact mul_nonneg hm (by linarith)

private theorem exponent_nonneg (m : ℝ) (hm : 1 ≤ m) :
    0 ≤ momentExponent m := by
  unfold momentExponent
  linarith

private theorem denominator_pos (m : ℝ) (hm : 5 ≤ m) : 0 < m^2-4 := by
  have h := mul_pos (show 0 < m-2 by linarith) (show 0 < m+2 by linarith)
  nlinarith only [h]

private theorem le_of_square_comparison {s t : ℝ} (ht : 0 ≤ t) (h : s^2 ≤ t^2) :
    s ≤ t := by
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0 < s+t by linarith only [hn, ht])
  nlinarith only [hp, h]

private theorem midpoint_le_of_product {M U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hprod : M^2 = U*V) : M ≤ (U+V)/2 := by
  apply le_of_square_comparison (show 0 ≤ (U+V)/2 by linarith)
  nlinarith only [hprod, sq_nonneg (U-V)]

theorem evenFactor_sq (m : ℝ) (hm : 5 ≤ m) :
    evenFactor m ^ 2 = (m^2-1)/(m^2-4) := by
  have hd := denominator_pos m hm
  have hn : 0 ≤ m^2-1 := by linarith only [hd]
  unfold evenFactor
  exact Real.sq_sqrt (div_nonneg hn hd.le)

theorem evenFactor_nonneg (m : ℝ) : 0 ≤ evenFactor m := by
  unfold evenFactor
  exact Real.sqrt_nonneg _

theorem evenFactor_bounds (m : ℝ) (hm : 5 ≤ m) :
    1 ≤ evenFactor m ∧ evenFactor m ≤ 1+3/(2*(m^2-4)) := by
  have hd := denominator_pos m hm
  have hc := evenFactor_nonneg m
  have ht : 0 ≤ 3/(m^2-4) := div_nonneg (by norm_num) hd.le
  have heq : (m^2-1)/(m^2-4) = 1+3/(m^2-4) := by
    field_simp [ne_of_gt hd] <;> ring
  have hsq : evenFactor m ^ 2 = 1+3/(m^2-4) := by
    rw [evenFactor_sq m hm, heq]
  have hhalf : 3/(2*(m^2-4)) = (3/(m^2-4))/2 := by
    field_simp [ne_of_gt hd] <;> ring
  constructor
  · apply le_of_square_comparison hc
    nlinarith only [hsq, ht]
  · rw [hhalf]
    nlinarith only [hsq, sq_nonneg (evenFactor m-1)]

/-! ## Interpolation of differences of powers -/

private def momentDensity (m u : ℝ) : ℝ :=
  (momentFactor m * momentExponent m) * u^(momentExponent m-1)

private theorem density_coefficient_identity (m : ℝ) (hm : 6 ≤ m) :
    (momentFactor m * momentExponent m)^2 =
      evenFactor m ^ 2 *
        ((momentFactor (m-1)*momentExponent (m-1)) *
          (momentFactor (m+1)*momentExponent (m+1))) := by
  have hd := denominator_pos m (by linarith : 5 ≤ m)
  rw [evenFactor_sq m (by linarith)]
  unfold momentFactor momentExponent
  field_simp [ne_of_gt hd] <;> ring

private theorem density_midpoint_power (m u : ℝ) (hm : 6 ≤ m) (hu : 0 ≤ u) :
    (u^(momentExponent m-1))^2 =
      u^(momentExponent (m-1)-1) * u^(momentExponent (m+1)-1) := by
  have hp : 0 ≤ momentExponent m-1 := by unfold momentExponent; linarith
  have hl : 0 ≤ momentExponent (m-1)-1 := by unfold momentExponent; linarith
  have hr : 0 ≤ momentExponent (m+1)-1 := by unfold momentExponent; linarith
  calc
    _ = u^(momentExponent m-1) * u^(momentExponent m-1) := by rw [pow_two]
    _ = u^((momentExponent m-1)+(momentExponent m-1)) :=
      (Real.rpow_add_of_nonneg hu hp hp).symm
    _ = u^((momentExponent (m-1)-1)+(momentExponent (m+1)-1)) := by
      rw [show (momentExponent m-1)+(momentExponent m-1) =
        (momentExponent (m-1)-1)+(momentExponent (m+1)-1) by
          unfold momentExponent; ring]
    _ = _ := Real.rpow_add_of_nonneg hu hl hr

private theorem momentDensity_nonneg (m u : ℝ) (hm : 5 ≤ m) (hu : 0 ≤ u) :
    0 ≤ momentDensity m u := by
  unfold momentDensity
  exact mul_nonneg
    (mul_nonneg (factor_nonneg m (by linarith)) (exponent_nonneg m (by linarith)))
    (Real.rpow_nonneg hu _)

private theorem momentDensity_continuous (m : ℝ) (hm : 5 ≤ m) :
    Continuous (momentDensity m) := by
  have hp : 0 ≤ momentExponent m-1 := by unfold momentExponent; linarith
  unfold momentDensity
  exact continuous_const.mul (Real.continuous_rpow_const hp)

private theorem density_mix (m u : ℝ) (hm : 6 ≤ m) (hu : 0 ≤ u) :
    momentDensity m u ≤ evenFactor m/2 *
      (momentDensity (m-1) u + momentDensity (m+1) u) := by
  let C := evenFactor m
  let L := momentDensity (m-1) u
  let R := momentDensity (m+1) u
  let M := momentDensity m u
  have hC : 0 ≤ C := evenFactor_nonneg m
  have hL : 0 ≤ L := momentDensity_nonneg (m-1) u (by linarith) hu
  have hR : 0 ≤ R := momentDensity_nonneg (m+1) u (by linarith) hu
  have hprod : M^2 = (C*L)*(C*R) := by
    dsimp [M, L, R, C, momentDensity]
    rw [mul_pow, density_coefficient_identity m hm, density_midpoint_power m u hm hu]
    ring
  have hA : 0 ≤ C*L := mul_nonneg hC hL
  have hB : 0 ≤ C*R := mul_nonneg hC hR
  have h := midpoint_le_of_product hA hB hprod
  change M ≤ C/2*(L+R)
  calc
    _ ≤ (C*L+C*R)/2 := h
    _ = _ := by ring

/-- Integration preserves a pointwise comparison with a weighted sum. -/
private theorem integral_le_mix (a b c : ℝ) (f g h : ℝ → ℝ)
    (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hpoint : ∀ t ∈ Set.Icc a b, f t ≤ c*(g t+h t)) :
    (∫ t in a..b, f t) ≤ c*((∫ t in a..b, g t)+(∫ t in a..b, h t)) := by
  have hc : Continuous (fun t : ℝ => c*(g t+h t)) := continuous_const.mul (hg.add hh)
  calc
    _ ≤ (∫ t in a..b, c*(g t+h t)) :=
      intervalIntegral.integral_mono_on hab (hf.intervalIntegrable a b)
        (hc.intervalIntegrable a b) hpoint
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hg.intervalIntegrable a b) (hh.intervalIntegrable a b)]

private theorem integral_momentDensity (m a b : ℝ) (hm : 1 < m) :
    (∫ t in a..b, momentDensity m t) =
      momentFactor m * (b^(momentExponent m)-a^(momentExponent m)) := by
  have hp : 0 < momentExponent m := by unfold momentExponent; linarith
  have hi : (∫ t in a..b, t^(momentExponent m-1)) =
      (b^(momentExponent m)-a^(momentExponent m))/momentExponent m := by
    have h := integral_rpow (a := a) (b := b) (r := momentExponent m-1)
      (Or.inl (by linarith : -1 < momentExponent m-1))
    rw [show momentExponent m-1+1 = momentExponent m by ring] at h
    exact h
  unfold momentDensity
  rw [intervalIntegral.integral_const_mul, hi]
  field_simp [ne_of_gt hp] <;> ring

/-- Weighted AM-GM on the densities gives the required excess interpolation. -/
theorem power_difference_mix (m v u : ℝ) (hm : 6 ≤ m) (hv : 0 ≤ v) (hvu : v ≤ u) :
    momentFactor m*(u^(momentExponent m)-v^(momentExponent m)) ≤
      evenFactor m/2 *
        (momentFactor (m-1)*(u^(momentExponent (m-1))-v^(momentExponent (m-1))) +
          momentFactor (m+1)*(u^(momentExponent (m+1))-v^(momentExponent (m+1)))) := by
  have h := integral_le_mix v u (evenFactor m/2)
    (momentDensity m) (momentDensity (m-1)) (momentDensity (m+1)) hvu
    (momentDensity_continuous m (by linarith))
    (momentDensity_continuous (m-1) (by linarith))
    (momentDensity_continuous (m+1) (by linarith))
    (fun t ht => density_mix m t hm (le_trans hv ht.1))
  rw [integral_momentDensity m v u (by linarith),
      integral_momentDensity (m-1) v u (by linarith),
      integral_momentDensity (m+1) v u (by linarith)] at h
  exact h

/-! ## Normalized moments and their baseline -/

def normalizedLeftMoment (m r : ℝ) : ℝ :=
  r^2*momentFactor m *
    (∫ y in (0 : ℝ)..1, (1-y)*(momentQuad r y)^(momentExponent m))

private def excessDensity (m r y : ℝ) : ℝ :=
  (r^2*(1-y)) * (momentFactor m *
    ((momentQuad r y)^(momentExponent m)-(y^2)^(momentExponent m)))

/-- This is r² m(m+1) times the excess moment of the manuscript. -/
def normalizedExcess (m r : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, excessDensity m r y

private theorem unit_rpow_integral (s : ℝ) (hs : 0 ≤ s) :
    (∫ y in (0 : ℝ)..1, y^s) = 1/(s+1) := by
  have h := integral_rpow (a := (0 : ℝ)) (b := 1) (r := s)
    (Or.inl (by linarith : -1 < s))
  have hs1 : s+1 ≠ 0 := ne_of_gt (by linarith)
  simpa [Real.zero_rpow hs1] using h

private theorem unit_weighted_rpow_integral (s : ℝ) (hs : 0 ≤ s) :
    (∫ y in (0 : ℝ)..1, (1-y)*y^s) = 1/((s+1)*(s+2)) := by
  have hf : Continuous (fun y : ℝ => y^s) := Real.continuous_rpow_const hs
  have hg : Continuous (fun y : ℝ => y^(s+1)) :=
    Real.continuous_rpow_const (by linarith : 0 ≤ s+1)
  calc
    _ = (∫ y in (0 : ℝ)..1, (y^s-y^(s+1))) := by
      apply intervalIntegral.integral_congr
      intro y hy
      have hy0 : 0 ≤ y := by
        rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
        exact hy.1
      change (1-y)*y^s = y^s-y^(s+1)
      rw [Real.rpow_add_of_nonneg hy0 hs (show (0 : ℝ) ≤ 1 by norm_num), Real.rpow_one]
      ring
    _ = (∫ y in (0 : ℝ)..1, y^s) - (∫ y in (0 : ℝ)..1, y^(s+1)) :=
      intervalIntegral.integral_sub (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
    _ = _ := by
      rw [unit_rpow_integral s hs, unit_rpow_integral (s+1) (by linarith)]
      have h1 : s+1 ≠ 0 := ne_of_gt (by linarith)
      have h2 : s+2 ≠ 0 := ne_of_gt (by linarith)
      have h2' : s+1+1 ≠ 0 := ne_of_gt (by linarith)
      field_simp [h1, h2, h2'] <;> ring

private theorem unit_baseline_integral (m : ℝ) (hm : 5 ≤ m) :
    (∫ y in (0 : ℝ)..1, (1-y)*(y^2)^(momentExponent m)) = 1/momentFactor m := by
  calc
    _ = (∫ y in (0 : ℝ)..1, (1-y)*y^(m-1)) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
      have hpow : (y^2)^(momentExponent m) = y^(m-1) := by
        calc
          _ = (y^(2 : ℝ))^(momentExponent m) := by rw [Real.rpow_two]
          _ = y^((2 : ℝ)*momentExponent m) := (Real.rpow_mul hy.1 _ _).symm
          _ = _ := by rw [show (2 : ℝ)*momentExponent m = m-1 by
            unfold momentExponent; ring]
      change (1-y)*(y^2)^(momentExponent m) = (1-y)*y^(m-1)
      rw [hpow]
    _ = _ := by
      rw [unit_weighted_rpow_integral (m-1) (by linarith)]
      unfold momentFactor
      rw [show m-1+1=m by ring, show m-1+2=m+1 by ring]

private theorem quad_pow_continuous (m r : ℝ) (hm : 5 ≤ m) :
    Continuous (fun y : ℝ => (momentQuad r y)^(momentExponent m)) := by
  have hq : Continuous (momentQuad r) := by unfold momentQuad; fun_prop
  exact (Real.continuous_rpow_const (exponent_nonneg m (by linarith))).comp hq

private theorem baseline_pow_continuous (m : ℝ) (hm : 5 ≤ m) :
    Continuous (fun y : ℝ => (y^2)^(momentExponent m)) := by
  have hq : Continuous (fun y : ℝ => y^2) := by fun_prop
  exact (Real.continuous_rpow_const (exponent_nonneg m (by linarith))).comp hq

private theorem excessDensity_continuous (m r : ℝ) (hm : 5 ≤ m) :
    Continuous (excessDensity m r) := by
  have hweight : Continuous (fun y : ℝ => r^2*(1-y)) := by fun_prop
  unfold excessDensity
  exact hweight.mul (continuous_const.mul
    ((quad_pow_continuous m r hm).sub (baseline_pow_continuous m hm)))

theorem normalizedLeftMoment_eq (m r : ℝ) (hm : 5 ≤ m) :
    normalizedLeftMoment m r = r^2 + normalizedExcess m r := by
  let f : ℝ → ℝ := fun y => (1-y)*(momentQuad r y)^(momentExponent m)
  let g : ℝ → ℝ := fun y => (1-y)*(y^2)^(momentExponent m)
  have hw : Continuous (fun y : ℝ => 1-y) := by fun_prop
  have hf : Continuous f := hw.mul (quad_pow_continuous m r hm)
  have hg : Continuous g := hw.mul (baseline_pow_continuous m hm)
  have hh : (fun y : ℝ => excessDensity m r y) =
      fun y => (r^2*momentFactor m)*(f y-g y) := by
    funext y
    dsimp [excessDensity, f, g]
    ring
  have hbase : (∫ y in (0 : ℝ)..1, g y) = 1/momentFactor m :=
    unit_baseline_integral m hm
  have hfn : momentFactor m ≠ 0 := by
    unfold momentFactor
    exact mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))
  unfold normalizedExcess normalizedLeftMoment
  rw [hh, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1), hbase]
  change r^2*momentFactor m*(∫ y in (0 : ℝ)..1, f y) = _
  field_simp [hfn] <;> ring

private theorem quad_ge_sq (r y : ℝ) (hr : r ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y^2 ≤ momentQuad r y := by
  have hysq : y^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy1) (show 0 ≤ 1+y by linarith)]
  have h := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hysq)
  unfold momentQuad
  nlinarith only [h]

theorem normalizedExcess_mix (m r : ℝ) (hm : 6 ≤ m) (hr : r ≤ 1) :
    normalizedExcess m r ≤ evenFactor m/2 *
      (normalizedExcess (m-1) r + normalizedExcess (m+1) r) := by
  unfold normalizedExcess
  apply integral_le_mix (0 : ℝ) 1 (evenFactor m/2)
    (excessDensity m r) (excessDensity (m-1) r) (excessDensity (m+1) r)
    (by norm_num) (excessDensity_continuous m r (by linarith))
    (excessDensity_continuous (m-1) r (by linarith))
    (excessDensity_continuous (m+1) r (by linarith))
  intro y hy
  have hyq := quad_ge_sq r y hr hy.1 hy.2
  have hw : 0 ≤ r^2*(1-y) := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hy.2)
  have h := power_difference_mix m (y^2) (momentQuad r y) hm (sq_nonneg y) hyq
  have hmul := mul_le_mul_of_nonneg_left h hw
  unfold excessDensity
  calc
    _ ≤ (r^2*(1-y)) * (evenFactor m/2 *
      (momentFactor (m-1)*((momentQuad r y)^(momentExponent (m-1))-(y^2)^(momentExponent (m-1))) +
        momentFactor (m+1)*((momentQuad r y)^(momentExponent (m+1))-(y^2)^(momentExponent (m+1))))) := hmul
    _ = _ := by ring

/-! ## The odd input and the even bound -/

theorem odd_normalizedLeftMoment_eq (k : ℕ) (r : ℝ) :
    normalizedLeftMoment (2*(k : ℝ)+1) r = oddNormalizedMoment k r := by
  unfold normalizedLeftMoment oddNormalizedMoment
  rw [show momentExponent (2*(k : ℝ)+1) = (k : ℝ) by unfold momentExponent; ring]
  simp only [Real.rpow_natCast, momentQuad, momentFactor]
  ring

theorem odd_normalizedExcess_le (k : ℕ) (r : ℝ) (hk : 2 ≤ k)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    normalizedExcess (2*(k : ℝ)+1) r ≤ 4*(1-r)-(1-r)^2 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h := normalizedLeftMoment_eq (2*(k : ℝ)+1) r (by linarith)
  rw [odd_normalizedLeftMoment_eq] at h
  nlinarith only [h, oddNormalizedMoment_le k r hk hr0 hr1]

/-- The even case with the exact interpolation factor. Here m = 2k. -/
theorem even_normalizedLeftMoment_le (k : ℕ) (r : ℝ) (hk : 3 ≤ k)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    normalizedLeftMoment (2*(k : ℝ)) r ≤
      r^2 + evenFactor (2*(k : ℝ))*(4*(1-r)-(1-r)^2) := by
  let m : ℝ := 2*(k : ℝ)
  let S : ℝ := 4*(1-r)-(1-r)^2
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm : 6 ≤ m := by dsimp [m]; linarith
  have hL : normalizedExcess (m-1) r ≤ S := by
    have hk1 : 2 ≤ k-1 := by omega
    have hcast : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hindex : m-1 = 2*((k-1 : ℕ) : ℝ)+1 := by
      rw [hcast]
      dsimp [m]
      ring
    rw [hindex]
    exact odd_normalizedExcess_le (k-1) r hk1 hr0 hr1
  have hR : normalizedExcess (m+1) r ≤ S :=
    odd_normalizedExcess_le k r (by omega) hr0 hr1
  have hC : 0 ≤ evenFactor m/2 := div_nonneg (evenFactor_nonneg m) (by norm_num)
  have hsum : normalizedExcess (m-1) r + normalizedExcess (m+1) r ≤ S+S :=
    add_le_add hL hR
  have hmul := mul_le_mul_of_nonneg_left hsum hC
  change normalizedLeftMoment m r ≤ r^2+evenFactor m*S
  rw [normalizedLeftMoment_eq m r (by linarith)]
  calc
    _ ≤ r^2+evenFactor m/2*(normalizedExcess (m-1) r+normalizedExcess (m+1) r) :=
      add_le_add_left (normalizedExcess_mix m r hm hr1) _
    _ ≤ r^2+evenFactor m/2*(S+S) := add_le_add_left hmul _
    _ = _ := by ring

theorem even_normalized_sub_le (k : ℕ) (r : ℝ) (hk : 3 ≤ k)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    normalizedLeftMoment (2*(k : ℝ)) r-r ≤
      (3+6/((2*(k : ℝ))^2-4))*(1-r) := by
  let m : ℝ := 2*(k : ℝ)
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm : 6 ≤ m := by dsimp [m]; linarith
  have hC := evenFactor_bounds m (by linarith)
  have hd := denominator_pos m (by linarith)
  have hCδ : 0 ≤ (evenFactor m-1)*(1-r)^2 :=
    mul_nonneg (sub_nonneg.mpr hC.1) (sq_nonneg _)
  have hbase : normalizedLeftMoment m r ≤
      r^2+evenFactor m*(4*(1-r)-(1-r)^2) :=
    even_normalizedLeftMoment_le k r hk hr0 hr1
  have hleft : normalizedLeftMoment m r-r ≤ (4*evenFactor m-1)*(1-r) := by
    nlinarith only [hbase, hCδ]
  have heq : 4*(3/(2*(m^2-4))) = 6/(m^2-4) := by
    field_simp [ne_of_gt hd] <;> ring
  have hcoeff : 4*evenFactor m-1 ≤ 3+6/(m^2-4) := by
    linarith only [hC.2, heq]
  exact le_trans hleft (mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr hr1))

/-! ## Return to the original real variable and combine the two parities -/

def leftMoment (m x : ℝ) : ℝ :=
  momentFactor m * (∫ v in (0 : ℝ)..x, v*((1-x^2)+(x-v)^2)^(momentExponent m))

theorem leftMoment_eq_normalized (m x : ℝ) :
    x^2*leftMoment m x = normalizedLeftMoment m (x^2) := by
  let f : ℝ → ℝ := fun v => v*((1-x^2)+(x-v)^2)^(momentExponent m)
  have hsub : (∫ v in (0 : ℝ)..x, f v) = x*(∫ y in (0 : ℝ)..1, f (x-x*y)) := by
    simpa [smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_sub_mul (a := (0 : ℝ)) (b := 1) f x x).symm
  have hf : (fun y : ℝ => f (x-x*y)) =
      fun y : ℝ => x*((1-y)*(momentQuad (x^2) y)^(momentExponent m)) := by
    funext y
    dsimp [f, momentQuad]
    rw [show x-(x-x*y)=x*y by ring, mul_pow, show x-x*y=x*(1-y) by ring]
    ring
  rw [hf, intervalIntegral.integral_const_mul] at hsub
  unfold leftMoment normalizedLeftMoment
  change x^2*(momentFactor m*(∫ v in (0 : ℝ)..x, f v)) = _
  rw [hsub]
  ring

def leftError (m : ℕ) : ℝ :=
  if m % 2 = 0 then 6/((m : ℝ)^2-4) else 0

/-- The uniform bound r(L_m-1) ≤ (3+ε_m)(1-r), for every m ≥ 5. -/
theorem uniform_leftMoment_le (m : ℕ) (x : ℝ) (hm : 5 ≤ m)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x^2*(leftMoment (m : ℝ) x-1) ≤ (3+leftError m)*(1-x^2) := by
  have hr0 : 0 ≤ x^2 := sq_nonneg x
  have hr1 : x^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1+x by linarith)]
  rw [mul_sub, leftMoment_eq_normalized, mul_one]
  let k := m/2
  by_cases he : m % 2 = 0
  · have hkm : m = 2*k := by dsimp [k]; omega
    have hk : 3 ≤ k := by omega
    have hcast : (m : ℝ) = 2*(k : ℝ) := by exact_mod_cast hkm
    have hE : leftError m = 6/((m : ℝ)^2-4) := by simp [leftError, he]
    rw [hE, hcast]
    exact even_normalized_sub_le k (x^2) hk hr0 hr1
  · have hkm : m = 2*k+1 := by dsimp [k]; omega
    have hk : 2 ≤ k := by omega
    have hcast : (m : ℝ) = 2*(k : ℝ)+1 := by exact_mod_cast hkm
    have hE : leftError m = 0 := by simp [leftError, he]
    rw [hE, hcast, add_zero, odd_normalizedLeftMoment_eq]
    linarith only [oddNormalizedMoment_le k (x^2) hk hr0 hr1]

theorem leftError_nonneg (m : ℕ) (hm : 5 ≤ m) : 0 ≤ leftError m := by
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold leftError
  split
  · exact div_nonneg (by norm_num) (denominator_pos (m : ℝ) hmR).le
  · exact le_rfl

/-- The manuscript's `D(L_m-1) ≤ (3+ε_m) B` using its geometric bounds. -/
theorem uniform_left_geometry (m : ℕ) (x D B : ℝ) (hm : 5 ≤ m)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hD0 : 0 ≤ D) (hD : D ≤ x^2)
    (hB : 1-x^2 ≤ B) :
    D*(leftMoment (m : ℝ) x-1) ≤ (3+leftError m)*B := by
  have hr1 : x^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1+x by linarith)]
  have hB0 : 0 ≤ B := le_trans (sub_nonneg.mpr hr1) hB
  have hc : 0 ≤ 3+leftError m := by linarith only [leftError_nonneg m hm]
  by_cases hL : 0 ≤ leftMoment (m : ℝ) x-1
  · calc
      _ ≤ x^2*(leftMoment (m : ℝ) x-1) := mul_le_mul_of_nonneg_right hD hL
      _ ≤ (3+leftError m)*(1-x^2) := uniform_leftMoment_le m x hm hx0 hx1
      _ ≤ _ := mul_le_mul_of_nonneg_left hB hc
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hD0 (le_of_lt (lt_of_not_ge hL)))
      (mul_nonneg hc hB0)

end SendovProof

#print axioms SendovProof.even_normalizedLeftMoment_le
#print axioms SendovProof.uniform_leftMoment_le
#print axioms SendovProof.uniform_left_geometry
