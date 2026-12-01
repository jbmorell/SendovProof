import SendovProof.OriginIntegralEstimates

/-!
# The analytical polar-origin incompatibility theorem

The origin estimates are imported from the preceding verified modules.
For the last polar estimate we prove the same hyperbolic bound as the
manuscript by a nonsingular ODE comparison. If R(u)=sqrt(u²+9) and
Y(u)=u exp(R(u)-3), then

  Y''(u)-Y(u) = exp(R(u)-3) u (R(u)-3)(2R(u)-3)/R(u)^3 >= 0.

Two first-order integrating factors compare Y with sinh, including at 0.
The rest of the module excludes the small degrees and combines the polar
bound with the previously verified origin contradiction.
-/

open MeasureTheory Set

noncomputable section

namespace SendovProof

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## A nonsingular proof of the hyperbolic estimate -/

private def hyperRadius (u : ℝ) : ℝ := Real.sqrt (u^2+9)

private def hyperExp (u : ℝ) : ℝ := Real.exp (hyperRadius u-3)

private def hyperY (u : ℝ) : ℝ := u*hyperExp u

private def hyperYprime (u : ℝ) : ℝ := hyperExp u*(1+u^2/hyperRadius u)

private def hyperRemainder (u : ℝ) : ℝ :=
  hyperExp u*(u*(hyperRadius u-3)*(2*hyperRadius u-3)/hyperRadius u^3)

private theorem hyperRadius_sq (u : ℝ) : hyperRadius u ^ 2 = u^2+9 := by
  unfold hyperRadius
  exact Real.sq_sqrt (by positivity)

private theorem hyperRadius_ge_three (u : ℝ) : 3 ≤ hyperRadius u := by
  have h0 : 0 ≤ hyperRadius u := by unfold hyperRadius; exact Real.sqrt_nonneg _
  have hs := hyperRadius_sq u
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0 < 3+hyperRadius u by linarith)
  nlinarith only [hs, hp, sq_nonneg u]

private theorem hyperRadius_pos (u : ℝ) : 0 < hyperRadius u :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (hyperRadius_ge_three u)

private theorem hyperRadius_zero : hyperRadius 0 = 3 := by
  have hsq : hyperRadius 0 ^ 2 = 9 := by simpa using hyperRadius_sq 0
  nlinarith only [hsq, hyperRadius_ge_three 0, sq_nonneg (hyperRadius 0-3)]

private theorem hyperRadius_deriv (u : ℝ) :
    HasDerivAt hyperRadius (u/hyperRadius u) u := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have hq : HasDerivAt (fun t : ℝ => t^2+9) (2*u) u := by
    convert (hid.pow 2).add_const (9 : ℝ) using 1 <;> ring
  have hd := hq.sqrt (show u^2+9 ≠ 0 by positivity)
  have hn : Real.sqrt (u^2+9) ≠ 0 := ne_of_gt (hyperRadius_pos u)
  unfold hyperRadius
  convert hd using 1 <;> field_simp [hn] <;> ring

private theorem hyperExp_deriv (u : ℝ) :
    HasDerivAt hyperExp (hyperExp u*(u/hyperRadius u)) u := by
  unfold hyperExp
  exact ((hyperRadius_deriv u).sub_const 3).exp

private theorem hyperY_deriv (u : ℝ) : HasDerivAt hyperY (hyperYprime u) u := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have hd := hid.mul (hyperExp_deriv u)
  unfold hyperY hyperYprime
  convert hd using 1 <;> ring

private theorem hyper_deriv_algebra (u R : ℝ) (hR : R ≠ 0) (hRsq : R^2=u^2+9) :
    (u/R)*(1+u^2/R)+(2*u*R-u^2*(u/R))/R^2 =
      u+u*(R-3)*(2*R-3)/R^3 := by
  have hh : (u/R)*(1+u^2/R)+(2*u*R-u^2*(u/R))/R^2-u =
      u*(R-3)*(2*R-3)/R^3 := by
    apply (eq_div_iff (pow_ne_zero 3 hR)).2
    calc
      _ = 3*u*R^2+u^3*R-u^3-u*R^3 := by field_simp [hR] <;> ring
      _ = _ := by
        have hp := congrArg (fun t : ℝ => u*(1-R)*t) hRsq
        nlinarith only [hp]
  linarith only [hh]

private theorem hyperYprime_deriv (u : ℝ) :
    HasDerivAt hyperYprime (hyperY u+hyperRemainder u) u := by
  let R := hyperRadius u
  let E := hyperExp u
  have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have hp : HasDerivAt (fun t : ℝ => t^2) (2*u) u := by
    convert hid.pow 2 using 1 <;> ring
  have hq : HasDerivAt (fun t : ℝ => 1+t^2/hyperRadius t)
      ((2*u*R-u^2*(u/R))/R^2) u :=
    (hp.div (hyperRadius_deriv u) (ne_of_gt (hyperRadius_pos u))).const_add 1
  have h := (hyperExp_deriv u).mul hq
  change HasDerivAt hyperYprime
    ((E*(u/R))*(1+u^2/R)+E*((2*u*R-u^2*(u/R))/R^2)) u at h
  have heq : (E*(u/R))*(1+u^2/R)+E*((2*u*R-u^2*(u/R))/R^2) =
      hyperY u+hyperRemainder u := by
    have ha := hyper_deriv_algebra u R (ne_of_gt (hyperRadius_pos u)) (hyperRadius_sq u)
    calc
      _ = E*((u/R)*(1+u^2/R)+(2*u*R-u^2*(u/R))/R^2) := by ring
      _ = E*(u+u*(R-3)*(2*R-3)/R^3) := by rw [ha]
      _ = _ := by unfold hyperY hyperRemainder; dsimp [R,E]; ring
  rw [heq] at h
  exact h

private theorem hyperRemainder_nonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ hyperRemainder u := by
  have hR := hyperRadius_ge_three u
  have h1 : 0 ≤ hyperRadius u-3 := sub_nonneg.mpr hR
  have h2 : 0 ≤ 2*hyperRadius u-3 := by linarith only [hR]
  unfold hyperRemainder hyperExp
  exact mul_nonneg (Real.exp_nonneg _)
    (div_nonneg (mul_nonneg (mul_nonneg hu h1) h2) (pow_nonneg (hyperRadius_pos u).le _))

private theorem increasing_from_zero (f f' : ℝ → ℝ)
    (hd : ∀ u : ℝ, HasDerivAt f (f' u) u)
    (hn : ∀ u : ℝ, 0 ≤ u → 0 ≤ f' u) (u : ℝ) (hu : 0 ≤ u) : f 0 ≤ f u := by
  have hdiff : Differentiable ℝ f := fun t => (hd t).differentiableAt
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      hdiff.continuous.continuousOn hdiff.differentiableOn
    intro t ht
    have ht' : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
    rw [(hd t).deriv]
    exact hn t ht'
  exact hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by simp)
    (show u ∈ Set.Ici (0 : ℝ) from hu) hu

private def hyperK (u : ℝ) : ℝ := Real.exp u*(hyperYprime u-hyperY u)

private theorem hyperK_deriv (u : ℝ) :
    HasDerivAt hyperK (Real.exp u*hyperRemainder u) u := by
  have h := (Real.hasDerivAt_exp u).mul ((hyperYprime_deriv u).sub (hyperY_deriv u))
  change HasDerivAt hyperK
    (Real.exp u*(hyperYprime u-hyperY u)+
      Real.exp u*(hyperY u+hyperRemainder u-hyperYprime u)) u at h
  convert h using 1 <;> ring

private theorem hyper_difference_lower (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u) ≤ hyperYprime u-hyperY u := by
  have h := increasing_from_zero hyperK (fun t => Real.exp t*hyperRemainder t)
    hyperK_deriv (fun t ht => mul_nonneg (Real.exp_nonneg t) (hyperRemainder_nonneg t ht)) u hu
  have h0 : hyperK 0 = 1 := by
    simp [hyperK, hyperYprime, hyperY, hyperExp, hyperRadius_zero]
  rw [h0] at h
  have he : Real.exp (-u)*Real.exp u = 1 := by rw [← Real.exp_add]; simp
  calc
    _ = Real.exp (-u)*1 := by ring
    _ ≤ Real.exp (-u)*hyperK u := mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = _ := by unfold hyperK; rw [← mul_assoc, he, one_mul]

private def hyperL (u : ℝ) : ℝ := Real.exp (-u)*hyperY u+(1/2:ℝ)*Real.exp ((-2:ℝ)*u)

private theorem hyperL_deriv (u : ℝ) :
    HasDerivAt hyperL (Real.exp (-u)*(hyperYprime u-hyperY u-Real.exp (-u))) u := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have hn := hid.neg.exp
  have hm := ((hid.const_mul (-2 : ℝ)).exp).const_mul (1/2 : ℝ)
  have h := (hn.mul (hyperY_deriv u)).add hm
  change HasDerivAt hyperL
    (Real.exp (-u)*(-1)*hyperY u+Real.exp (-u)*hyperYprime u+
      (1/2 : ℝ)*(Real.exp ((-2 : ℝ)*u)*((-2 : ℝ)*1))) u at h
  have he : Real.exp ((-2 : ℝ)*u) = Real.exp (-u)*Real.exp (-u) := by
    rw [show (-2 : ℝ)*u=(-u)+(-u) by ring, Real.exp_add]
  rw [he] at h
  convert h using 1 <;> ring

/-- The exponential majorant of sinh, with the constant 9 of the paper. -/
theorem sinh_le_radius_exp (u : ℝ) (hu : 0 ≤ u) :
    Real.sinh u ≤ u*Real.exp (Real.sqrt (u^2+9)-3) := by
  have h := increasing_from_zero hyperL
    (fun t => Real.exp (-t)*(hyperYprime t-hyperY t-Real.exp (-t))) hyperL_deriv
    (fun t ht => mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hyper_difference_lower t ht))) u hu
  have h0 : hyperL 0 = (1/2 : ℝ) := by norm_num [hyperL, hyperY]
  rw [h0] at h
  have he1 : Real.exp u*Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have he2 : Real.exp u*Real.exp ((-2 : ℝ)*u) = Real.exp (-u) := by
    rw [← Real.exp_add, show u+(-2:ℝ)*u=-u by ring]
  have he : Real.exp u*hyperL u = hyperY u+(1/2:ℝ)*Real.exp (-u) := by
    unfold hyperL
    calc
      _ = (Real.exp u*Real.exp (-u))*hyperY u+
          (1/2:ℝ)*(Real.exp u*Real.exp ((-2:ℝ)*u)) := by ring
      _ = _ := by rw [he1, he2, one_mul]
  have hl := mul_le_mul_of_nonneg_left h (Real.exp_nonneg u)
  rw [he] at hl
  change Real.sinh u ≤ hyperY u
  rw [Real.sinh_eq]
  linarith only [hl]

theorem hyperbolic_sinh_div_le (u : ℝ) (hu : 0 < u) :
    Real.sinh u/u ≤ Real.exp (Real.sqrt (u^2+9)-3) := by
  apply (div_le_iff₀ hu).2
  simpa only [mul_comm] using sinh_le_radius_exp u hu.le

/-- Exactly the logarithmic hyperbolic inequality in the manuscript. -/
theorem hyperbolic_log_bound (u : ℝ) (hu : 0 < u) :
    Real.log (Real.sinh u/u) ≤ Real.sqrt (u^2+9)-3 := by
  have hs : 0 < Real.sinh u := by
    rw [Real.sinh_eq]
    have h := Real.exp_lt_exp.mpr (show -u < u by linarith)
    exact div_pos (sub_pos.mpr h) (by norm_num)
  calc
    _ ≤ Real.log (Real.exp (Real.sqrt (u^2+9)-3)) :=
      Real.log_le_log (div_pos hs hu) (hyperbolic_sinh_div_le u hu)
    _ = _ := Real.log_exp _

/-! ## The polar quadratic and its small-degree estimate -/

def polarQ (a x t : ℝ) : ℝ :=
  a^2+2*a*polarA a*x*t+(polarA a)^2*t^2

def polarIntegral (m a x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (polarQ a x t)^(m/2)

private theorem polarQ_nonneg (a x t : ℝ) (ha0 : 0 ≤ a) (hA : 0 ≤ polarA a)
    (hx0 : -1 ≤ x) (ht0 : 0 ≤ t) : 0 ≤ polarQ a x t := by
  have hpos : 0 ≤ 2*a*polarA a*t*(x+1) := by
    exact mul_nonneg (by positivity) (by linarith)
  unfold polarQ
  nlinarith only [hpos, sq_nonneg (a-polarA a*t)]

private theorem polarQ_le_square (a x t : ℝ) (ha0 : 0 ≤ a) (hA : 0 ≤ polarA a)
    (hx1 : x ≤ 1) (ht0 : 0 ≤ t) : polarQ a x t ≤ (a+polarA a*t)^2 := by
  have hpos : 0 ≤ 2*a*polarA a*t*(1-x) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hx1)
  unfold polarQ
  nlinarith only [hpos]

private theorem polar_integrand_cont (m a x : ℝ) (hm : 0 ≤ m) :
    Continuous (fun t : ℝ => (polarQ a x t)^(m/2)) := by
  have hq : Continuous (polarQ a x) := by unfold polarQ; fun_prop
  exact (Real.continuous_rpow_const (show 0 ≤ m/2 by positivity)).comp hq

private theorem rpow_square_half_nat (v : ℝ) (m : ℕ) (hv : 0 ≤ v) :
    (v^2)^((m : ℝ)/2) = v^m := by
  calc
    _ = (v^(2 : ℝ))^((m : ℝ)/2) := by rw [Real.rpow_two]
    _ = v^((2 : ℝ)*((m : ℝ)/2)) := (Real.rpow_mul hv _ _).symm
    _ = _ := by rw [show (2 : ℝ)*((m : ℝ)/2)=(m : ℝ) by ring, Real.rpow_natCast]

private theorem polarIntegral_le_affine (m : ℕ) (a x : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    polarIntegral (m : ℝ) a x ≤ ∫ t in (0 : ℝ)..1, (a+polarA a*t)^m := by
  have hA := polarA_pos a ha0 ha1
  have hf := polar_integrand_cont (m : ℝ) a x (by positivity)
  have hg : Continuous (fun t : ℝ => (a+polarA a*t)^m) := by fun_prop
  unfold polarIntegral
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
  intro t ht
  have hQ := polarQ_nonneg a x t ha0.le hA.le hx0 ht.1
  have hle := polarQ_le_square a x t ha0.le hA.le hx1 ht.1
  have hv : 0 ≤ a+polarA a*t := add_nonneg ha0.le (mul_nonneg hA.le ht.1)
  calc
    _ ≤ ((a+polarA a*t)^2)^((m : ℝ)/2) := Real.rpow_le_rpow hQ hle (by positivity)
    _ = _ := rpow_square_half_nat _ m hv

/-- A pointwise quartic mean bound for the four small natural exponents. -/
private theorem small_power_chord (m : ℕ) (v : ℝ) (hm0 : 1 ≤ m) (hm4 : m ≤ 4)
    (hv : 0 ≤ v) : v^m ≤ (1-(m : ℝ)/4)+((m : ℝ)/4)*v^4 := by
  have hm : m=1 ∨ m=2 ∨ m=3 ∨ m=4 := by omega
  rcases hm with h|h|h|h
  · subst m
    have hp := mul_nonneg (sq_nonneg (v-1)) (show 0 ≤ v^2+2*v+3 by positivity)
    norm_num <;> nlinarith only [hp]
  · subst m
    norm_num <;> nlinarith only [sq_nonneg (v^2-1)]
  · subst m
    have hp := mul_nonneg (sq_nonneg (v-1)) (show 0 ≤ 3*v^2+2*v+1 by positivity)
    norm_num <;> nlinarith only [hp]
  · subst m
    norm_num

private theorem affine_small_power_lt_one (m : ℕ) (a : ℝ) (hm0 : 1 ≤ m) (hm4 : m ≤ 4)
    (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ t in (0 : ℝ)..1, (a+polarA a*t)^m) < 1 := by
  let c : ℝ := (m : ℝ)/4
  let f : ℝ → ℝ := fun t => (a+polarA a*t)^m
  let g : ℝ → ℝ := fun t => (1-c)+c*(a+polarA a*t)^4
  have hA := polarA_pos a ha0 ha1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc : 0 < c := by dsimp [c]; positivity
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hcomp : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ g t := by
    intro t ht
    exact small_power_chord m (a+polarA a*t) hm0 hm4
      (add_nonneg ha0.le (mul_nonneg hA.le ht.1))
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1) hcomp
  have hgc : Continuous (fun _ : ℝ => 1-c) := continuous_const
  have hg4 : Continuous (fun t : ℝ => c*(a+polarA a*t)^4) := by fun_prop
  have hval : (∫ t in (0 : ℝ)..1, g t) =
      (1-c)+c*(∫ t in (0 : ℝ)..1, (a+polarA a*t)^4) := by
    change (∫ t in (0 : ℝ)..1, (1-c)+c*(a+polarA a*t)^4) = _
    rw [intervalIntegral.integral_add (hgc.intervalIntegrable 0 1) (hg4.intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp [smul_eq_mul]
  have hquartic : (∫ t in (0 : ℝ)..1, (a+polarA a*t)^4) < 1 :=
    quartic_polar_lt_one a ha0 ha1
  have hlt := mul_lt_mul_of_pos_left hquartic hc
  change (∫ t in (0 : ℝ)..1, f t) < 1
  calc
    _ ≤ (∫ t in (0 : ℝ)..1, g t) := hi
    _ = (1-c)+c*(∫ t in (0 : ℝ)..1, (a+polarA a*t)^4) := hval
    _ < _ := by linarith only [hlt]

theorem polar_small_degree_lt_one (m : ℕ) (a x : ℝ) (hm0 : 1 ≤ m) (hm4 : m ≤ 4)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    polarIntegral (m : ℝ) a x < 1 :=
  lt_of_le_of_lt (polarIntegral_le_affine m a x ha0 ha1 hx0 hx1)
    (affine_small_power_lt_one m a hm0 hm4 ha0 ha1)

/-! ## Strict exponential comparison and integration -/

def polarAlpha (m a : ℝ) : ℝ := m*polarA a/2

def polarExponent (m a x t : ℝ) : ℝ :=
  polarAlpha m a*((1+originD a x)*t-1)

def polarExponentialIntegral (m a x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.exp (polarExponent m a x t)

private theorem polarQ_affine_identity (a x t : ℝ) :
    polarQ a x t = 1+polarA a*((1+originD a x)*t-1)-(polarA a)^2*t*(1-t) := by
  unfold polarQ polarA originD originB
  ring

private theorem polar_exp_power (m a x t : ℝ) :
    (Real.exp (polarA a*((1+originD a x)*t-1)))^(m/2) = Real.exp (polarExponent m a x t) := by
  rw [← Real.exp_mul]
  unfold polarExponent polarAlpha
  congr 1
  ring

private theorem polar_pointwise_exp_le (m a x t : ℝ) (hm : 0 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (polarQ a x t)^(m/2) ≤ Real.exp (polarExponent m a x t) := by
  have hA := polarA_pos a ha0 ha1
  have hQ := polarQ_nonneg a x t ha0.le hA.le hx0 ht0
  have hgap : 0 ≤ (polarA a)^2*t*(1-t) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) ht0) (sub_nonneg.mpr ht1)
  have hmaj : polarQ a x t ≤ 1+polarA a*((1+originD a x)*t-1) := by
    rw [polarQ_affine_identity]
    linarith only [hgap]
  have h : polarQ a x t ≤ Real.exp (polarA a*((1+originD a x)*t-1)) :=
    le_trans hmaj (by
      simpa only [add_comm] using Real.add_one_le_exp (polarA a*((1+originD a x)*t-1)))
  calc
    _ ≤ (Real.exp (polarA a*((1+originD a x)*t-1)))^(m/2) :=
      Real.rpow_le_rpow hQ h (by positivity)
    _ = _ := polar_exp_power m a x t

private theorem polar_pointwise_exp_lt (m a x t : ℝ) (hm : 0 < m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (ht0 : 0 < t) (ht1 : t < 1) :
    (polarQ a x t)^(m/2) < Real.exp (polarExponent m a x t) := by
  have hA := polarA_pos a ha0 ha1
  have hQ := polarQ_nonneg a x t ha0.le hA.le hx0 ht0.le
  have hgap : 0 < (polarA a)^2*t*(1-t) :=
    mul_pos (mul_pos (pow_pos hA _) ht0) (sub_pos.mpr ht1)
  have hmaj : polarQ a x t < 1+polarA a*((1+originD a x)*t-1) := by
    rw [polarQ_affine_identity]
    linarith only [hgap]
  have h : polarQ a x t < Real.exp (polarA a*((1+originD a x)*t-1)) :=
    lt_of_lt_of_le hmaj (by
      simpa only [add_comm] using Real.add_one_le_exp (polarA a*((1+originD a x)*t-1)))
  calc
    _ < (Real.exp (polarA a*((1+originD a x)*t-1)))^(m/2) :=
      Real.rpow_lt_rpow hQ h (by positivity)
    _ = _ := polar_exp_power m a x t

private theorem polar_exp_cont (m a x : ℝ) :
    Continuous (fun t : ℝ => Real.exp (polarExponent m a x t)) := by
  unfold polarExponent
  fun_prop

theorem polarIntegral_lt_exponential (m a x : ℝ) (hm : 0 < m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) :
    polarIntegral m a x < polarExponentialIntegral m a x := by
  let f : ℝ → ℝ := fun t => (polarQ a x t)^(m/2)
  let g : ℝ → ℝ := fun t => Real.exp (polarExponent m a x t)
  have hf : Continuous f := polar_integrand_cont m a x hm.le
  have hg : Continuous g := polar_exp_cont m a x
  have hp : 0 < (∫ t in (0 : ℝ)..1, g t-f t) := by
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) (hg.sub hf).continuousOn
    · intro t ht
      exact sub_nonneg.mpr (polar_pointwise_exp_le m a x t hm.le ha0 ha1 hx0 ht.1.le ht.2)
    · refine ⟨(1/2 : ℝ), ?_, ?_⟩
      · constructor <;> norm_num
      · exact sub_pos.mpr (polar_pointwise_exp_lt m a x (1/2) hm ha0 ha1 hx0 (by norm_num) (by norm_num))
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable 0 1) (hf.intervalIntegrable 0 1)] at hp
  change (∫ t in (0 : ℝ)..1, f t) < (∫ t in (0 : ℝ)..1, g t)
  linarith only [hp]

private theorem polarD_pos_of_raw (m a x : ℝ) (hm : 0 < m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (hpolar : 1 ≤ polarIntegral m a x) :
    0 < originD a x := by
  have hStrict := lt_of_le_of_lt hpolar (polarIntegral_lt_exponential m a x hm ha0 ha1 hx0)
  have hA := polarA_pos a ha0 ha1
  have hα : 0 ≤ polarAlpha m a := by unfold polarAlpha; positivity
  by_contra! hd
  let f : ℝ → ℝ := fun t => Real.exp (polarExponent m a x t)
  have hf : Continuous f := polar_exp_cont m a x
  have hg : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have hcomp : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ 1 := by
    intro t ht
    have hmul := mul_nonpos_of_nonneg_of_nonpos ht.1 hd
    have hinner : (1+originD a x)*t-1 ≤ 0 := by nlinarith only [hmul, ht.2]
    have harg : polarExponent m a x t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα hinner
    change Real.exp (polarExponent m a x t) ≤ 1
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr harg
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1) hcomp
  have hone : (∫ t in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp [smul_eq_mul]
  rw [hone] at hi
  change polarExponentialIntegral m a x ≤ 1 at hi
  exact (not_lt_of_ge hi) hStrict

private theorem affine_exp_scaled (c d : ℝ) :
    c*(∫ t in (0 : ℝ)..1, Real.exp (d+c*t)) = Real.exp (d+c)-Real.exp d := by
  have hsub : c*(∫ t in (0 : ℝ)..1, Real.exp (d+c*t)) =
      ∫ u in d..(d+c), Real.exp u := by
    simpa [smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) Real.exp c d)
  rw [hsub, integral_exp]

private theorem centered_exp_scaled (h η : ℝ) :
    (2*h)*(∫ t in (0 : ℝ)..1, Real.exp (-η-h+2*h*t)) =
      2*Real.exp (-η)*Real.sinh h := by
  rw [affine_exp_scaled (2*h) (-η-h), show -η-h+2*h=-η+h by ring,
    show -η-h=(-η)+(-h) by ring, Real.exp_add, Real.exp_add, Real.sinh_eq]
  ring

/-! ## The strict polar bound -/

theorem strict_polar_bound (m a x : ℝ) (hm : 0 < m) (ha0 : 0 < a) (ha1 : a < 1)
    (hx0 : -1 ≤ x) (hx1 : x ≤ 1) (hpolar : 1 ≤ polarIntegral m a x) :
    6*originB a x < m*polarA a*originD a x := by
  let A := polarA a
  let B := originB a x
  let D := originD a x
  let α := polarAlpha m a
  let h : ℝ := α*(1+D)/2
  let η : ℝ := α*B/2
  have hA : 0 < A := polarA_pos a ha0 ha1
  have hB : 0 < B := originB_pos a x ha0 ha1 hx1
  have hD : 0 < D := polarD_pos_of_raw m a x hm ha0 ha1 hx0 hpolar
  have hBD : B=1-D := by dsimp [B,D,originD]; ring
  have hα : 0 < α := by change 0 < m*A/2; positivity
  have hh : 0 < h := by
    change 0 < α*(1+D)/2
    exact div_pos (mul_pos hα (by linarith)) (by norm_num)
  have hη : 0 < η := by
    change 0 < α*B/2
    exact div_pos (mul_pos hα hB) (by norm_num)
  have hI := lt_of_le_of_lt hpolar (polarIntegral_lt_exponential m a x hm ha0 ha1 hx0)
  have hcenter : polarExponentialIntegral m a x =
      ∫ t in (0 : ℝ)..1, Real.exp (-η-h+2*h*t) := by
    unfold polarExponentialIntegral
    apply intervalIntegral.integral_congr
    intro t _
    change Real.exp (α*((1+D)*t-1)) = Real.exp (-η-h+2*h*t)
    congr 1
    dsimp [η,h]
    rw [hBD]
    ring
  rw [hcenter] at hI
  have htwo : 0 < 2*h := by positivity
  have hscaled := mul_lt_mul_of_pos_left hI htwo
  rw [mul_one, centered_exp_scaled h η] at hscaled
  have hSinh : Real.sinh h ≤ h*Real.exp (hyperRadius h-3) := sinh_le_radius_exp h hh.le
  have hcmp : 2*h < (2*Real.exp (-η))*(h*Real.exp (hyperRadius h-3)) :=
    lt_of_lt_of_le hscaled (mul_le_mul_of_nonneg_left hSinh (by positivity))
  have heq : (2*Real.exp (-η))*(h*Real.exp (hyperRadius h-3)) =
      (2*h)*Real.exp (hyperRadius h-3-η) := by
    calc
      _ = (2*h)*(Real.exp (-η)*Real.exp (hyperRadius h-3)) := by ring
      _ = _ := by rw [← Real.exp_add, show -η+(hyperRadius h-3)=hyperRadius h-3-η by ring]
  rw [heq] at hcmp
  have he : 1 < Real.exp (hyperRadius h-3-η) := by
    by_contra! hn
    have ht := mul_le_mul_of_nonneg_left hn htwo.le
    rw [mul_one] at ht
    exact (not_lt_of_ge ht) hcmp
  have harg : 0 < hyperRadius h-3-η := by
    apply Real.exp_lt_exp.mp
    simpa only [Real.exp_zero] using he
  have hrpos := hyperRadius_pos h
  have hsq : η^2+6*η < h^2 := by
    have hp := mul_pos (show 0 < hyperRadius h-(η+3) by linarith only [harg])
      (show 0 < hyperRadius h+(η+3) by linarith only [hrpos,hη])
    nlinarith only [hp, hyperRadius_sq h]
  have hdiff : h^2-η^2 = α^2*D := by
    dsimp [h,η]
    rw [hBD]
    ring
  have hηeq : 6*η=3*α*B := by dsimp [η]; ring
  have hstrict : 3*α*B < α^2*D := by nlinarith only [hsq,hdiff,hηeq]
  have hbound : 3*B < α*D := by
    by_contra! hn
    have hp := mul_le_mul_of_nonneg_left hn hα.le
    nlinarith only [hp,hstrict]
  change 6*B < m*A*D
  change 3*B < (m*A/2)*D at hbound
  nlinarith only [hbound]

/-! ## The scalar incompatibility, in every degree -/

/-- The two integral inequalities in the manuscript are incompatible. -/
theorem analytical_polar_origin_incompatibility (m : ℕ) (a x : ℝ) (hm : 1 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (hx1 : x ≤ 1)
    (hpolar : 1 ≤ polarIntegral (m : ℝ) a x)
    (horigin : (m : ℝ)*polarA a+a*x ≤
      (1-x^2)/(2*(m : ℝ))+originMoment (m : ℝ) a x) : False := by
  have hm5 : 5 ≤ m := by
    by_contra! hn
    have hm4 : m ≤ 4 := by omega
    exact (not_lt_of_ge hpolar) (polar_small_degree_lt_one m a x hm hm4 ha0 ha1 hx0 hx1)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp := strict_polar_bound (m : ℝ) a x hmR ha0 ha1 hx0 hx1 hpolar
  exact origin_inequality_impossible_of_polar_bound m a x hm5 ha0 ha1 hx1 hp horigin

/-- The same result written explicitly with the manuscript's integrands. -/
theorem analytical_polar_origin_incompatibility_raw (m : ℕ) (a x : ℝ) (hm : 1 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (hx1 : x ≤ 1)
    (hpolar : 1 ≤ (∫ t in (0 : ℝ)..1,
      (a^2+2*a*(1-a^2)*x*t+(1-a^2)^2*t^2)^((m : ℝ)/2)))
    (horigin : (m : ℝ)*(1-a^2)+a*x ≤ (1-x^2)/(2*(m : ℝ))+
      a^2*((m : ℝ)*((m : ℝ)+1))*
        (∫ t in (0 : ℝ)..1, t*(1-2*a*x*t+a^2*t^2)^(((m : ℝ)-1)/2))) : False := by
  apply analytical_polar_origin_incompatibility m a x hm ha0 ha1 hx0 hx1
  · exact hpolar
  · exact horigin

end SendovProof

#print axioms SendovProof.hyperbolic_log_bound
#print axioms SendovProof.polar_small_degree_lt_one
#print axioms SendovProof.strict_polar_bound
#print axioms SendovProof.analytical_polar_origin_incompatibility
#print axioms SendovProof.analytical_polar_origin_incompatibility_raw
