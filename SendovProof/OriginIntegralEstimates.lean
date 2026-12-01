import SendovProof.EvenIntegralEstimates

/-!
# SendovProof: the remaining origin integral

This module proves both bounds for the part of G_m beyond the minimum of
the quadratic.  It combines them with the verified uniform left bound,
establishing D(G_m-1) <= (24/5) B, and then proves the final arithmetic
contradiction conditional on the polar bound m A D > 6 B.
-/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace SendovProof

set_option autoImplicit false
set_option maxHeartbeats 2000000

def polarA (a : ℝ) : ℝ := 1-a^2

def originBeta (a x t : ℝ) : ℝ := 1-2*a*x*t+a^2*t^2

def originB (a x : ℝ) : ℝ := 1-2*a*x+a^2

def originD (a x : ℝ) : ℝ := 1-originB a x

def originMoment (m a x : ℝ) : ℝ :=
  a^2*momentFactor m *
    (∫ t in (0 : ℝ)..1, t*(originBeta a x t)^(momentExponent m))

def tailMoment (m r z : ℝ) : ℝ :=
  r*momentFactor m *
    (∫ w in (0 : ℝ)..z, (1+w)*(momentQuad r w)^(momentExponent m))

private theorem origin_factor_nonneg (m : ℝ) (hm : 0 ≤ m) :
    0 ≤ momentFactor m := by
  unfold momentFactor
  exact mul_nonneg hm (by linarith)

private theorem origin_exponent_nonneg (m : ℝ) (hm : 1 ≤ m) :
    0 ≤ momentExponent m := by
  unfold momentExponent
  linarith

private theorem sq_le_one_of_mem (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x^2 ≤ 1 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1+x by linarith)]

private theorem quad_nonneg (r w : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ momentQuad r w := by
  unfold momentQuad
  exact add_nonneg (sub_nonneg.mpr hr1) (mul_nonneg hr0 (sq_nonneg w))

private theorem quad_pow_cont (r p : ℝ) (hp : 0 ≤ p) :
    Continuous (fun w : ℝ => (momentQuad r w)^p) := by
  have hq : Continuous (momentQuad r) := by unfold momentQuad; fun_prop
  exact (Real.continuous_rpow_const hp).comp hq

private theorem tail_integrand_cont (m r : ℝ) (hm : 5 ≤ m) :
    Continuous (fun w : ℝ => (1+w)*(momentQuad r w)^(momentExponent m)) := by
  have hc : Continuous (fun w : ℝ => 1+w) := by fun_prop
  exact hc.mul (quad_pow_cont r (momentExponent m) (origin_exponent_nonneg m (by linarith)))

private theorem shifted_integrand_cont (m x : ℝ) (hm : 5 ≤ m) :
    Continuous (fun v : ℝ => v*((1-x^2)+(x-v)^2)^(momentExponent m)) := by
  have hq : Continuous (fun v : ℝ => (1-x^2)+(x-v)^2) := by fun_prop
  exact continuous_id.mul ((Real.continuous_rpow_const
    (origin_exponent_nonneg m (by linarith))).comp hq)

/-! ## The change of variable and splitting at the minimum -/

theorem originMoment_eq_shift_integral (m a x : ℝ) :
    originMoment m a x = momentFactor m *
      (∫ v in (0 : ℝ)..a, v*((1-x^2)+(x-v)^2)^(momentExponent m)) := by
  let f : ℝ → ℝ := fun v => v*((1-x^2)+(x-v)^2)^(momentExponent m)
  have hsub : (∫ v in (0 : ℝ)..a, f v) =
      a*(∫ t in (0 : ℝ)..1, f (a*t)) := by
    simpa [smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f a).symm
  have hf : (fun t : ℝ => f (a*t)) =
      fun t : ℝ => a*(t*(originBeta a x t)^(momentExponent m)) := by
    funext t
    dsimp [f, originBeta]
    rw [show (1-x^2)+(x-a*t)^2 = 1-2*a*x*t+a^2*t^2 by ring]
    ring
  rw [hf, intervalIntegral.integral_const_mul] at hsub
  unfold originMoment
  change a^2*momentFactor m*(∫ t in (0 : ℝ)..1, t*(originBeta a x t)^(momentExponent m)) =
    momentFactor m*(∫ v in (0 : ℝ)..a, f v)
  rw [hsub]
  ring

theorem originMoment_le_left (m a x : ℝ) (hm : 5 ≤ m)
    (ha0 : 0 ≤ a) (hax : a ≤ x) (hx1 : x ≤ 1) :
    originMoment m a x ≤ leftMoment m x := by
  let f : ℝ → ℝ := fun v => v*((1-x^2)+(x-v)^2)^(momentExponent m)
  have hx0 : 0 ≤ x := le_trans ha0 hax
  have hdelta : 0 ≤ 1-x^2 := sub_nonneg.mpr (sq_le_one_of_mem x hx0 hx1)
  have hf : Continuous f := shifted_integrand_cont m x hm
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a x)
  have hn : 0 ≤ (∫ v in a..x, f v) := by
    apply intervalIntegral.integral_nonneg hax
    intro v hv
    dsimp [f]
    exact mul_nonneg (le_trans ha0 hv.1)
      (Real.rpow_nonneg (add_nonneg hdelta (sq_nonneg _)) _)
  have hi : (∫ v in (0 : ℝ)..a, f v) ≤ ∫ v in (0 : ℝ)..x, f v := by
    linarith only [hadd, hn]
  rw [originMoment_eq_shift_integral]
  unfold leftMoment
  exact mul_le_mul_of_nonneg_left hi (origin_factor_nonneg m (by linarith))

theorem originMoment_sub_left_eq_tail (m a x : ℝ) (hm : 5 ≤ m) (hx : x ≠ 0) :
    originMoment m a x-leftMoment m x = tailMoment m (x^2) ((a-x)/x) := by
  let z : ℝ := (a-x)/x
  let f : ℝ → ℝ := fun v => v*((1-x^2)+(x-v)^2)^(momentExponent m)
  have hf : Continuous f := shifted_integrand_cont m x hm
  have htop : x+x*z = a := by
    dsimp [z]
    field_simp [hx] <;> ring
  have hsub : (∫ v in x..a, f v) = x*(∫ w in (0 : ℝ)..z, f (x+x*w)) := by
    simpa [smul_eq_mul, htop] using
      (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := z) f x x).symm
  have hfun : (fun w : ℝ => f (x+x*w)) =
      fun w : ℝ => x*((1+w)*(momentQuad (x^2) w)^(momentExponent m)) := by
    funext w
    dsimp [f, momentQuad]
    rw [show (1-x^2)+(x-(x+x*w))^2 = (1-x^2)+x^2*w^2 by ring]
    ring
  rw [hfun, intervalIntegral.integral_const_mul] at hsub
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 x) (hf.intervalIntegrable x a)
  calc
    _ = momentFactor m*(∫ v in x..a, f v) := by
      rw [originMoment_eq_shift_integral]
      unfold leftMoment
      change momentFactor m*(∫ v in (0 : ℝ)..a, f v)-
        momentFactor m*(∫ v in (0 : ℝ)..x, f v) = _
      rw [← hadd]
      ring
    _ = _ := by
      unfold tailMoment
      change momentFactor m*(∫ v in x..a, f v) = x^2*momentFactor m*
        (∫ w in (0 : ℝ)..z, (1+w)*(momentQuad (x^2) w)^(momentExponent m))
      rw [hsub]
      ring

/-! ## The two endpoint bounds for the tail integral -/

private theorem integral_one_add (z : ℝ) :
    (∫ w in (0 : ℝ)..z, (1 : ℝ)+w) = z+z^2/2 := by
  have hf : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 z :=
    continuous_const.intervalIntegrable 0 z
  have hg : IntervalIntegrable (fun w : ℝ => w) volume 0 z :=
    continuous_id.intervalIntegrable 0 z
  have hpow : (∫ w in (0 : ℝ)..z, w) = z^2/2 := by
    simpa using (integral_pow (a := (0 : ℝ)) (b := z) 1)
  rw [intervalIntegral.integral_add hf hg, intervalIntegral.integral_const, hpow]
  simp [smul_eq_mul]

theorem tailMoment_endpoint_one (m r z : ℝ) (hm : 5 ≤ m)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz0 : 0 ≤ z) :
    tailMoment m r z ≤ r*momentFactor m*(momentQuad r z)^(momentExponent m)*(z+z^2/2) := by
  let p := momentExponent m
  let f : ℝ → ℝ := fun w => (1+w)*(momentQuad r w)^p
  let g : ℝ → ℝ := fun w => (momentQuad r z)^p*(1+w)
  have hp : 0 ≤ p := origin_exponent_nonneg m (by linarith)
  have hf : Continuous f := tail_integrand_cont m r hm
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hcomp : ∀ w ∈ Set.Icc (0 : ℝ) z, f w ≤ g w := by
    intro w hw
    have hsq : w^2 ≤ z^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hw.2) (show 0 ≤ z+w by linarith [hw.1])]
    have hq : momentQuad r w ≤ momentQuad r z := by
      unfold momentQuad
      exact add_le_add_left (mul_le_mul_of_nonneg_left hsq hr0) _
    have hpow := Real.rpow_le_rpow (quad_nonneg r w hr0 hr1) hq hp
    calc
      f w ≤ (1+w)*(momentQuad r z)^p := mul_le_mul_of_nonneg_left hpow (by linarith [hw.1])
      _ = g w := by dsimp [g]; ring
  have hi := intervalIntegral.integral_mono_on (μ := volume) hz0 (hf.intervalIntegrable 0 z)
    (hg.intervalIntegrable 0 z) hcomp
  change (∫ w in (0 : ℝ)..z, f w) ≤
    (∫ w in (0 : ℝ)..z, (momentQuad r z)^p*(1+w)) at hi
  rw [intervalIntegral.integral_const_mul, integral_one_add] at hi
  unfold tailMoment
  change r*momentFactor m*(∫ w in (0 : ℝ)..z, f w) ≤ _
  have hcoef : 0 ≤ r*momentFactor m := mul_nonneg hr0 (origin_factor_nonneg m (by linarith))
  calc
    _ ≤ r*momentFactor m*((momentQuad r z)^p*(z+z^2/2)) :=
      mul_le_mul_of_nonneg_left hi hcoef
    _ = _ := by dsimp [p]; ring

private theorem affine_rpow_scaled (d r z p : ℝ) (hp : 0 ≤ p) :
    r*z*(p+1)*(∫ w in (0 : ℝ)..z, (d+r*z*w)^p) =
      (d+r*z^2)^(p+1)-d^(p+1) := by
  have hsub : r*z*(∫ w in (0 : ℝ)..z, (d+r*z*w)^p) =
      ∫ u in d..d+r*z^2, u^p := by
    simpa [smul_eq_mul, pow_two, mul_assoc] using
      (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := z)
        (fun u : ℝ => u^p) (r*z) d)
  have hi := integral_rpow (a := d) (b := d+r*z^2) (r := p)
    (Or.inl (by linarith : -1 < p))
  have hp1 : p+1 ≠ 0 := ne_of_gt (by linarith)
  calc
    _ = (p+1)*(r*z*(∫ w in (0 : ℝ)..z, (d+r*z*w)^p)) := by ring
    _ = (p+1)*(∫ u in d..d+r*z^2, u^p) := by rw [hsub]
    _ = _ := by rw [hi]; field_simp [hp1] <;> ring

private theorem quadratic_rpow_scaled (d r z p : ℝ) (hp : 0 ≤ p) :
    2*r*(p+1)*(∫ w in (0 : ℝ)..z, w*(d+r*w^2)^p) =
      (d+r*z^2)^(p+1)-d^(p+1) := by
  let F : ℝ → ℝ := fun w => (d+r*w^2)^(p+1)
  have hd (w : ℝ) : HasDerivAt F (2*r*(p+1)*(w*(d+r*w^2)^p)) w := by
    have hid : HasDerivAt (fun t : ℝ => t) 1 w := hasDerivAt_id w
    have hq : HasDerivAt (fun t : ℝ => d+r*t^2) (2*r*w) w := by
      convert ((hid.pow 2).const_mul r).const_add d using 1 <;> ring
    have h := hq.rpow_const (p := p+1) (Or.inr (by linarith : 1 ≤ p+1))
    rw [show p+1-1=p by ring] at h
    unfold F
    convert h using 1 <;> ring
  have hq : Continuous (fun w : ℝ => d+r*w^2) := by fun_prop
  have hpow : Continuous (fun w : ℝ => (d+r*w^2)^p) := (Real.continuous_rpow_const hp).comp hq
  have hc : Continuous (fun w : ℝ => 2*r*(p+1)*(w*(d+r*w^2)^p)) :=
    continuous_const.mul (continuous_id.mul hpow)
  have hi : (∫ w in (0 : ℝ)..z, 2*r*(p+1)*(w*(d+r*w^2)^p)) = F z-F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hd w)
      (hc.intervalIntegrable 0 z)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa [F] using hi

theorem tailMoment_endpoint_two (m r z : ℝ) (hm : 5 ≤ m)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz0 : 0 < z) :
    tailMoment m r z ≤ m*(1+2/z)*
      ((momentQuad r z)^(momentExponent m+1)-(1-r)^(momentExponent m+1)) := by
  let p := momentExponent m
  let f : ℝ → ℝ := fun w => (1+w)*(momentQuad r w)^p
  let g : ℝ → ℝ := fun w => ((1-r)+r*z*w)^p
  let h : ℝ → ℝ := fun w => w*(momentQuad r w)^p
  let C : ℝ := (momentQuad r z)^(p+1)-(1-r)^(p+1)
  have hp : 0 ≤ p := origin_exponent_nonneg m (by linarith)
  have hf : Continuous f := tail_integrand_cont m r hm
  have hg : Continuous g := by
    have hq : Continuous (fun w : ℝ => (1-r)+r*z*w) := by fun_prop
    exact (Real.continuous_rpow_const hp).comp hq
  have hh : Continuous h := continuous_id.mul (quad_pow_cont r p hp)
  have hgh : Continuous (fun w : ℝ => g w+h w) := hg.add hh
  have hcomp : ∀ w ∈ Set.Icc (0 : ℝ) z, f w ≤ g w+h w := by
    intro w hw
    have hsq : w^2 ≤ z*w := by
      nlinarith only [mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]
    have hq : momentQuad r w ≤ (1-r)+r*z*w := by
      have hh' := mul_le_mul_of_nonneg_left hsq hr0
      unfold momentQuad
      nlinarith only [hh']
    have hpow := Real.rpow_le_rpow (quad_nonneg r w hr0 hr1) hq hp
    calc
      f w = (momentQuad r w)^p+h w := by dsimp [f, h]; ring
      _ ≤ g w+h w := add_le_add_right hpow _
  have hi := intervalIntegral.integral_mono_on (μ := volume) hz0.le (hf.intervalIntegrable 0 z)
    (hgh.intervalIntegrable 0 z) hcomp
  rw [intervalIntegral.integral_add (hg.intervalIntegrable 0 z) (hh.intervalIntegrable 0 z)] at hi
  have hA : r*z*(p+1)*(∫ w in (0 : ℝ)..z, g w) = C := by
    simpa [g, C, momentQuad] using affine_rpow_scaled (1-r) r z p hp
  have hB : 2*r*(p+1)*(∫ w in (0 : ℝ)..z, h w) = C := by
    simpa [h, C, momentQuad] using quadratic_rpow_scaled (1-r) r z p hp
  have hA' : r*momentFactor m*(∫ w in (0 : ℝ)..z, g w) = (2*m/z)*C := by
    rw [← hA]
    unfold momentFactor
    dsimp [p, momentExponent]
    field_simp [ne_of_gt hz0] <;> ring
  have hB' : r*momentFactor m*(∫ w in (0 : ℝ)..z, h w) = m*C := by
    rw [← hB]
    unfold momentFactor
    dsimp [p, momentExponent]
    ring
  have hcoef : 0 ≤ r*momentFactor m := mul_nonneg hr0 (origin_factor_nonneg m (by linarith))
  unfold tailMoment
  change r*momentFactor m*(∫ w in (0 : ℝ)..z, f w) ≤ m*(1+2/z)*C
  calc
    _ ≤ r*momentFactor m*((∫ w in (0 : ℝ)..z, g w)+(∫ w in (0 : ℝ)..z, h w)) :=
      mul_le_mul_of_nonneg_left hi hcoef
    _ = r*momentFactor m*(∫ w in (0 : ℝ)..z, g w)+
        r*momentFactor m*(∫ w in (0 : ℝ)..z, h w) := by ring
    _ = _ := by rw [hA', hB']; ring

/-! ## The uniform exponential decay -/

theorem origin_log_bound (B : ℝ) (hB0 : 0 < B) (hB1 : B ≤ 1) :
    2*(1-B)/(1+B) ≤ -Real.log B := by
  have ht : 0 ≤ (1-B)/B := div_nonneg (sub_nonneg.mpr hB1) hB0.le
  have h := Real.le_log_one_add_of_nonneg ht
  have h1 : 1+(1-B)/B = B⁻¹ := by field_simp [ne_of_gt hB0] <;> ring
  have hden : (1-B)/B+2 ≠ 0 := ne_of_gt (by linarith)
  have hden' : 1+B ≠ 0 := ne_of_gt (by linarith)
  have h2 : 2*((1-B)/B)/((1-B)/B+2) = 2*(1-B)/(1+B) := by
    first
    | apply (div_eq_div_iff hden hden').2
    | apply (div_eq_div_iff₀ hden hden').2
    field_simp [ne_of_gt hB0] <;> ring
  rw [h1, Real.log_inv, h2] at h
  exact h

private theorem exp_three_gt_twenty : (20 : ℝ) < Real.exp 3 := by
  have h := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private theorem exp_tau_lower (τ : ℝ) (hτ : 6 ≤ τ) :
    20*(τ/6)^2 ≤ Real.exp (τ/2) := by
  let y : ℝ := (τ-6)/4
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hlin : τ/6 ≤ y+1 := by dsimp [y]; linarith
  have hpow : (τ/6)^2 ≤ (Real.exp y)^2 := by
    have h := le_trans hlin (Real.add_one_le_exp y)
    simpa only [pow_two] using mul_le_mul h h (by linarith : 0 ≤ τ/6) (Real.exp_nonneg y)
  have heq : Real.exp (τ/2) = Real.exp 3*(Real.exp y)^2 := by
    rw [show τ/2=3+(y+y) by dsimp [y]; ring, Real.exp_add, Real.exp_add, pow_two]
  calc
    _ ≤ 20*(Real.exp y)^2 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ Real.exp 3*(Real.exp y)^2 :=
      mul_le_mul_of_nonneg_right exp_three_gt_twenty.le (sq_nonneg _)
    _ = _ := heq.symm

private theorem rpow_previous (B p : ℝ) (hB : 0 < B) : B^p = B^(p-1)*B := by
  calc
    _ = B^((p-1)+1) := by rw [show p-1+1=p by ring]
    _ = _ := by rw [Real.rpow_add hB, Real.rpow_one]

theorem origin_decay_bounds (m B D : ℝ) (hm : 6 ≤ m) (hB0 : 0 < B) (hD0 : 0 < D)
    (hBD : B+D=1) (hτ : 6 ≤ m*D) :
    (m*D)^2*B^(momentExponent m-1) ≤ 9/5 ∧
      (m*D)*B^(momentExponent m) ≤ 3/10 := by
  have hB1 : B ≤ 1 := by linarith only [hBD, hD0]
  have hB_eq : 1-B = D := by linarith only [hBD]
  have hlog := origin_log_bound B hB0 hB1
  rw [hB_eq] at hlog
  have hden : 0 < 1+B := by linarith
  have hp : 0 ≤ momentExponent m-1 := by unfold momentExponent; linarith
  have hratio : m*D/2 ≤ (m-3)*D/(1+B) := by
    apply (le_div_iff₀ hden).2
    have h := mul_nonneg hD0.le (sub_nonneg.mpr hτ)
    rw [show B=1-D by linarith only [hBD]]
    nlinarith only [h]
  have hlogscale : m*D/2 ≤ (momentExponent m-1)*(-Real.log B) := by
    calc
      _ ≤ (m-3)*D/(1+B) := hratio
      _ = (momentExponent m-1)*(2*D/(1+B)) := by unfold momentExponent; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hp
  let s : ℝ := B^(momentExponent m-1)
  let τ : ℝ := m*D
  have hs : 0 ≤ s := Real.rpow_nonneg hB0.le _
  have hτ' : 6 ≤ τ := hτ
  have hEmul : Real.exp (τ/2)*s ≤ 1 := by
    calc
      _ = Real.exp (τ/2+Real.log B*(momentExponent m-1)) := by
        dsimp [s]
        rw [Real.rpow_def_of_pos hB0, Real.exp_add]
      _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.mpr
        dsimp [τ]
        nlinarith only [hlogscale]
      _ = _ := Real.exp_zero
  have hfirst : τ^2*s ≤ 9/5 := by
    have h := mul_le_mul_of_nonneg_right (exp_tau_lower τ hτ') hs
    nlinarith only [h, hEmul]
  have hsplit : B^(momentExponent m) = s*B := rpow_previous B (momentExponent m) hB0
  have hsecond : τ*B^(momentExponent m) ≤ 3/10 := by
    rw [hsplit]
    have hτs : 0 ≤ τ*s := mul_nonneg (by linarith) hs
    have h₁ := mul_le_mul_of_nonneg_right hB1 hτs
    have h₂ := mul_le_mul_of_nonneg_right hτ' hτs
    nlinarith only [h₁, h₂, hfirst]
  exact ⟨hfirst, hsecond⟩

/-! ## Combining the two endpoint estimates -/

theorem tailMoment_scaled_le (m r z B D : ℝ) (hm : 6 ≤ m)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hz0 : 0 < z) (hz1 : z < 1)
    (hB : B=momentQuad r z) (hD : D=r*(1-z^2)) (hB0 : 0 < B)
    (hτ : 6 ≤ m*D) : D*tailMoment m r z ≤ (3/2)*(1+1/m)*B := by
  have hm0 : 0 < m := by linarith
  have hD0 : 0 < D := by
    rw [hD]
    have h : 0 < 1-z^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hz1) (show 0 < 1+z by linarith)]
    exact mul_pos hr0 h
  have hBD : B+D=1 := by rw [hB, hD]; unfold momentQuad; ring
  have hs := origin_decay_bounds m B D hm hB0 hD0 hBD hτ
  let p := momentExponent m
  have hp : 0 ≤ p := origin_exponent_nonneg m (by linarith)
  have hBp : 0 ≤ B^p := Real.rpow_nonneg hB0.le _
  have hmF := origin_factor_nonneg m hm0.le
  have hInv : 0 ≤ 1/m := by positivity
  by_cases hz : z ≤ 1/2
  · have hzsq : z^2 ≤ 1/4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1/2+z by linarith)]
    have hsmall : z+z^2/2 ≤ (5/6)*(1-z^2) := by nlinarith only [hz, hzsq]
    have hT := tailMoment_endpoint_one m r z (by linarith) hr0.le hr1 hz0.le
    rw [← hB] at hT
    change tailMoment m r z ≤ r*momentFactor m*B^p*(z+z^2/2) at hT
    have hc : 0 ≤ r*momentFactor m*B^p := mul_nonneg (mul_nonneg hr0.le hmF) hBp
    have hT' := le_trans hT (mul_le_mul_of_nonneg_left hsmall hc)
    have hfac : momentFactor m*D^2 = (1+1/m)*(m*D)^2 := by
      unfold momentFactor
      field_simp [ne_of_gt hm0] <;> ring
    have hcoef : 0 ≤ (5/6:ℝ)*(1+1/m)*B := by positivity
    calc
      _ ≤ D*(r*momentFactor m*B^p*((5/6)*(1-z^2))) :=
        mul_le_mul_of_nonneg_left hT' hD0.le
      _ = (5/6)*(momentFactor m*D^2)*B^p := by rw [hD]; ring
      _ = ((5/6)*(1+1/m)*B)*((m*D)^2*B^(p-1)) := by
        rw [hfac, rpow_previous B p hB0]
        ring
      _ ≤ ((5/6)*(1+1/m)*B)*(9/5) := mul_le_mul_of_nonneg_left hs.1 hcoef
      _ = _ := by ring
  · have hz' : (1/2 : ℝ) ≤ z := le_of_lt (lt_of_not_ge hz)
    have hzfactor : 1+2/z ≤ 5 := by
      have h : (2 : ℝ)/z ≤ 4 := (div_le_iff₀ hz0).2 (by linarith only [hz'])
      linarith only [h]
    have hT := tailMoment_endpoint_two m r z (by linarith) hr0.le hr1 hz0
    rw [← hB] at hT
    change tailMoment m r z ≤ m*(1+2/z)*(B^(p+1)-(1-r)^(p+1)) at hT
    have hcoef : 0 ≤ m*(1+2/z) := by positivity
    have hdelta : 0 ≤ (1-r)^(p+1) := Real.rpow_nonneg (sub_nonneg.mpr hr1) _
    have hP : 0 ≤ B^(p+1) := Real.rpow_nonneg hB0.le _
    have hT' : tailMoment m r z ≤ m*5*B^(p+1) := by
      calc
        _ ≤ m*(1+2/z)*B^(p+1) := le_trans hT
          (mul_le_mul_of_nonneg_left (sub_le_self _ hdelta) hcoef)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzfactor hm0.le) hP
    have hPsplit : B^(p+1) = B^p*B := by rw [Real.rpow_add hB0, Real.rpow_one]
    calc
      _ ≤ D*(m*5*B^(p+1)) := mul_le_mul_of_nonneg_left hT' hD0.le
      _ = (5*B)*((m*D)*B^p) := by rw [hPsplit]; ring
      _ ≤ (5*B)*(3/10) := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = (3/2)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hInv]) hB0.le

/-! ## Degree constants and the polar geometry -/

private theorem square_lower (M c : ℝ) (hc : 0 ≤ c) (hM : c ≤ M) : c^2 ≤ M^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ M+c by linarith)]

private theorem left_coeff_le (m : ℕ) (hm : 5 ≤ m) : 3+leftError m ≤ (24/5 : ℝ) := by
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs := square_lower (m : ℝ) 5 (by norm_num) hmR
  have hd : 0 < (m : ℝ)^2-4 := by linarith only [hs]
  have hbound : (6 : ℝ)/((m : ℝ)^2-4) ≤ 1 := (div_le_iff₀ hd).2 (by linarith only [hs])
  by_cases he : m % 2=0
  · rw [show leftError m = 6/((m : ℝ)^2-4) by simp [leftError, he]]
    linarith only [hbound]
  · simp [leftError, he] <;> norm_num

private theorem tail_coeff_le (m : ℕ) (hm : 7 ≤ m) :
    3+leftError m+(3/2)*(1+1/(m : ℝ)) ≤ (24/5 : ℝ) := by
  have hm7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  by_cases he : m % 2=0
  · have hm8 : 8 ≤ m := by omega
    have hm8R : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
    have hs := square_lower (m : ℝ) 8 (by norm_num) hm8R
    have hd : 0 < (m : ℝ)^2-4 := by linarith only [hs]
    have hE : (6 : ℝ)/((m : ℝ)^2-4) ≤ 1/10 := (div_le_iff₀ hd).2 (by linarith only [hs])
    have hI : (1 : ℝ)/(m : ℝ) ≤ 1/8 := (div_le_iff₀ hm0).2 (by linarith only [hm8R])
    rw [show leftError m = 6/((m : ℝ)^2-4) by simp [leftError, he]]
    linarith only [hE, hI]
  · have hI : (1 : ℝ)/(m : ℝ) ≤ 1/7 := (div_le_iff₀ hm0).2 (by linarith only [hm7])
    rw [show leftError m = 0 by simp [leftError, he]]
    linarith only [hI]

theorem polarA_pos (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : 0 < polarA a := by
  unfold polarA
  nlinarith only [mul_pos (sub_pos.mpr ha1) (show 0 < 1+a by linarith)]

theorem originB_pos (a x : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hx1 : x ≤ 1) :
    0 < originB a x := by
  unfold originB
  have hsub : 0 < 1-a := sub_pos.mpr ha1
  have hsq : 0 < (1-a)^2 := pow_pos hsub _
  have h := mul_nonneg (show 0 ≤ 2*a by positivity) (sub_nonneg.mpr hx1)
  nlinarith only [hsq, h]

theorem originB_geometry (a x : ℝ) : originB a x = (1-x^2)+(a-x)^2 := by
  unfold originB
  ring

theorem originD_geometry (a x : ℝ) : originD a x = x^2-(a-x)^2 := by
  unfold originD originB
  ring

theorem origin_geometry_of_polar_bound (m : ℕ) (a x : ℝ) (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx1 : x ≤ 1)
    (hpolar : 6*originB a x < (m : ℝ)*polarA a*originD a x) :
    0 < polarA a ∧ 0 < originB a x ∧ 0 < originD a x ∧ originD a x < 1 ∧
      a/2 < x ∧ originD a x ≤ x^2 ∧ 1-x^2 ≤ originB a x := by
  have hA := polarA_pos a ha0 ha1
  have hB := originB_pos a x ha0 ha1 hx1
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hD : 0 < originD a x := by
    by_contra! hd
    have hcoef : 0 ≤ (m : ℝ)*polarA a := mul_nonneg (by linarith) hA.le
    have h := mul_nonpos_of_nonneg_of_nonpos hcoef hd
    linarith only [h, hpolar, hB]
  have hD1 : originD a x < 1 := by unfold originD; linarith only [hB]
  have hx : a/2 < x := by
    by_contra! hh
    have h := mul_nonpos_of_nonneg_of_nonpos ha0.le (show 2*x-a ≤ 0 by linarith)
    have he : originD a x = a*(2*x-a) := by unfold originD originB; ring
    rw [he] at hD
    linarith only [hD, h]
  have hDr : originD a x ≤ x^2 := by rw [originD_geometry]; nlinarith only [sq_nonneg (a-x)]
  have hδB : 1-x^2 ≤ originB a x := by rw [originB_geometry]; nlinarith only [sq_nonneg (a-x)]
  exact ⟨hA, hB, hD, hD1, hx, hDr, hδB⟩

/-! ## The uniform origin estimate and the final numerical contradiction -/

/-- The core analytical estimate, equation (api-combined-origin). -/
theorem uniform_origin_bound (m : ℕ) (a x : ℝ) (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx1 : x ≤ 1)
    (hpolar : 6*originB a x < (m : ℝ)*polarA a*originD a x) :
    originD a x*(originMoment (m : ℝ) a x-1) ≤ (24/5)*originB a x := by
  let A := polarA a
  let B := originB a x
  let D := originD a x
  let M : ℝ := (m : ℝ)
  rcases origin_geometry_of_polar_bound m a x hm ha0 ha1 hx1 hpolar with
    ⟨hA, hB, hD, hD1, hx, hDr, hδB⟩
  change 0 < A at hA
  change 0 < B at hB
  change 0 < D at hD
  change D < 1 at hD1
  change D ≤ x^2 at hDr
  change 1-x^2 ≤ B at hδB
  change 6*B < M*A*D at hpolar
  change D*(originMoment M a x-1) ≤ (24/5)*B
  have hx0 : 0 < x := by linarith only [ha0, hx]
  have hM5 : 5 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hM0 : 0 < M := by linarith
  have hLeft := uniform_left_geometry m x D B hm hx0.le hx1 hD.le hDr hδB
  by_cases hax : a ≤ x
  · have hG := originMoment_le_left M a x hM5 ha0.le hax hx1
    calc
      _ ≤ D*(leftMoment M x-1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hG 1) hD.le
      _ ≤ (3+leftError m)*B := hLeft
      _ ≤ _ := mul_le_mul_of_nonneg_right (left_coeff_le m hm) hB.le
  · have hxa : x < a := lt_of_not_ge hax
    let z : ℝ := (a-x)/x
    have hz0 : 0 < z := div_pos (sub_pos.mpr hxa) hx0
    have hz1 : z < 1 := by
      dsimp [z]
      apply (div_lt_iff₀ hx0).2
      linarith only [hx]
    have hAB : A < B := by
      dsimp [A, B, polarA, originB]
      nlinarith only [mul_pos (show 0 < 2*a by positivity) (sub_pos.mpr hxa)]
    have hτ : 6 < M*D := by
      by_contra! hn
      have h := mul_le_mul_of_nonneg_right hn hA.le
      nlinarith only [h, hAB, hpolar]
    have hM7 : 7 ≤ m := by
      have hM6 : 6 < M := lt_trans hτ (by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hD1 hM0)
      have hnat : 6 < m := by dsimp [M] at hM6; exact_mod_cast hM6
      omega
    have hM7R : 7 ≤ M := by dsimp [M]; exact_mod_cast hM7
    have hz_eq : x*z = a-x := by dsimp [z]; field_simp [ne_of_gt hx0] <;> ring
    have hzs : x^2*z^2 = (a-x)^2 := by
      calc
        _ = (x*z)^2 := by ring
        _ = _ := by rw [hz_eq]
    have hBz : B=momentQuad (x^2) z := by
      unfold momentQuad
      rw [hzs]
      exact originB_geometry a x
    have hDz : D=x^2*(1-z^2) := by
      change originD a x = _
      rw [originD_geometry]
      nlinarith only [hzs]
    have hTail := tailMoment_scaled_le M (x^2) z B D (by linarith only [hM7R] : 6 ≤ M)
      (by positivity) (sq_le_one_of_mem x hx0.le hx1) hz0 hz1 hBz hDz hB hτ.le
    have hSplit : originMoment M a x-leftMoment M x=tailMoment M (x^2) z :=
      originMoment_sub_left_eq_tail M a x hM5 (ne_of_gt hx0)
    calc
      _ = D*(leftMoment M x-1)+D*tailMoment M (x^2) z := by rw [← hSplit]; ring
      _ ≤ (3+leftError m)*B+(3/2)*(1+1/M)*B := add_le_add hLeft hTail
      _ = (3+leftError m+(3/2)*(1+1/M))*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (tail_coeff_le m hM7) hB.le

/-- Once the strict polar bound is established, the raw origin inequality is impossible. -/
theorem origin_inequality_impossible_of_polar_bound (m : ℕ) (a x : ℝ) (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx1 : x ≤ 1)
    (hpolar : 6*originB a x < (m : ℝ)*polarA a*originD a x)
    (horigin : (m : ℝ)*polarA a+a*x ≤ (1-x^2)/(2*(m : ℝ))+originMoment (m : ℝ) a x) :
    False := by
  let M : ℝ := (m : ℝ)
  let A := polarA a
  let B := originB a x
  let D := originD a x
  let δ : ℝ := 1-x^2
  let G := originMoment M a x
  rcases origin_geometry_of_polar_bound m a x hm ha0 ha1 hx1 hpolar with
    ⟨hA, hB, hD, hD1, hx, hDr, hδB⟩
  have hG := uniform_origin_bound m a x hm ha0 ha1 hx1 hpolar
  change 0 < A at hA
  change 0 < B at hB
  change 0 < D at hD
  change D < 1 at hD1
  change δ ≤ B at hδB
  change D*(G-1) ≤ (24/5)*B at hG
  change 6*B < M*A*D at hpolar
  change M*A+a*x ≤ δ/(2*M)+G at horigin
  have hM5 : 5 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hM0 : 0 < M := by linarith
  have hx0 : 0 ≤ x := by linarith only [hx,ha0]
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr (sq_le_one_of_mem x hx0 hx1)
  have hax : a*x=1-(A+B)/2 := by dsimp [A,B,polarA,originB]; ring
  have h₁ : (M-1/2)*A ≤ G-1+B/2+δ/(2*M) := by nlinarith only [horigin,hax]
  have hmul := mul_le_mul_of_nonneg_right h₁ hD.le
  have hδfrac : δ/(2*M) ≤ B/10 := by
    apply (div_le_iff₀ (show 0 < 2*M by positivity)).2
    nlinarith only [hδB, mul_nonneg hB.le (sub_nonneg.mpr hM5)]
  have hrest : 0 ≤ B/2+δ/(2*M) := by positivity
  have hrestD : D*(B/2+δ/(2*M)) ≤ B/2+δ/(2*M) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hD1.le hrest
  have hu : (M-1/2)*A*D ≤ (27/5)*B := by
    have hl : (M-1/2)*A*D ≤ D*(G-1)+(B/2+δ/(2*M)) := by
      nlinarith only [hmul,hrestD]
    linarith only [hl,hG,hδfrac]
  have hcoef : (9/10)*M ≤ M-1/2 := by linarith only [hM5]
  have hlower := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hA.le hD.le)
  have hstrict := mul_lt_mul_of_pos_left hpolar (by norm_num : (0:ℝ) < 9/10)
  have hl : (27/5)*B < (M-1/2)*A*D := by nlinarith only [hlower,hstrict]
  exact (not_lt_of_ge hu) hl

end SendovProof

#print axioms SendovProof.tailMoment_endpoint_one
#print axioms SendovProof.tailMoment_endpoint_two
#print axioms SendovProof.origin_decay_bounds
#print axioms SendovProof.tailMoment_scaled_le
#print axioms SendovProof.uniform_origin_bound
#print axioms SendovProof.origin_inequality_impossible_of_polar_bound
