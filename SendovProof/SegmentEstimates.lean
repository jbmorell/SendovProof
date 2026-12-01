import SendovProof.FiniteMeanEstimates

/-!
# The complex segment estimates

This module derives the two scalar integral inequalities from the
finite products and the four identities in the manuscript.
All products, including omitted products, are over finite index sets.
-/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace SendovProof

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## Calculus of finite products of complex-valued functions -/

theorem complex_real_cast_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) t := by
  have h : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  simpa using h.ofReal_comp

theorem continuous_finset_complex_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ) :
    (∀ i ∈ s, Continuous (f i)) →
    Continuous (fun t : ℝ => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.prod_empty] using
      (continuous_const : Continuous (fun _ : ℝ => (1:ℂ)))
  | @insert a s ha ih =>
    intro hf
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have he : (fun t : ℝ => ∏ i ∈ insert a s, f i t) =
        (fun t : ℝ => f a t*(∏ i ∈ s, f i t)) := by
      funext t
      rw [Finset.prod_insert ha]
    rw [he]
    exact ha'.mul hs'

theorem continuous_finset_complex_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ) :
    (∀ i ∈ s, Continuous (f i)) →
    Continuous (fun t : ℝ => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.sum_empty] using
      (continuous_const : Continuous (fun _ : ℝ => (0:ℂ)))
  | @insert a s ha ih =>
    intro hf
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have he : (fun t : ℝ => ∑ i ∈ insert a s, f i t) =
        (fun t : ℝ => f a t+(∑ i ∈ s, f i t)) := by
      funext t
      rw [Finset.sum_insert ha]
    rw [he]
    exact ha'.add hs'

theorem hasDerivAt_finset_complex_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ) (d : ι → ℂ) (t : ℝ) :
    (∀ i ∈ s, HasDerivAt (f i) (d i) t) →
    HasDerivAt (fun x : ℝ => ∏ i ∈ s, f i x)
      (∑ i ∈ s, d i*(∏ j ∈ s.erase i, f j t)) t := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.prod_empty, Finset.sum_empty] using
      (hasDerivAt_const t (1:ℂ))
  | @insert a s ha ih =>
    intro hf
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have he : (fun x : ℝ => ∏ i ∈ insert a s, f i x) =
        (fun x : ℝ => f a x*(∏ i ∈ s, f i x)) := by
      funext x
      rw [Finset.prod_insert ha]
    rw [he, weighted_omitted_sum_insert s a (fun i => f i t) d ha]
    exact ha'.mul hs'

/-! ## The two segment products -/

def polarSegment {ι : Type*}
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (t : ℝ) : ℂ :=
  ∏ i ∈ s, ((a:ℂ)+((polarA a*t:ℝ):ℂ)*q i)

def originFactor (a : ℝ) (q : ℂ) (t : ℝ) : ℂ :=
  1-(a:ℂ)*(t:ℂ)*q

def originSegment {ι : Type*}
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (t : ℝ) : ℂ :=
  ∏ i ∈ s, originFactor a (q i) t

def originOmit {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (i : ι) (t : ℝ) : ℂ :=
  ∏ j ∈ s.erase i, originFactor a (q j) t

def originRemainder {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (t : ℝ) : ℂ :=
  (t:ℂ)*(∑ i ∈ s, (q i)^2*originOmit s a q i t)

theorem origin_factor_affine (a : ℝ) (q : ℂ) (t : ℝ) :
    originFactor a q t = (1:ℂ)+((-a*t:ℝ):ℂ)*q := by
  unfold originFactor
  push_cast <;> ring

theorem origin_factor_deriv (a : ℝ) (q : ℂ) (t : ℝ) :
    HasDerivAt (originFactor a q) (-(a:ℂ)*q) t := by
  have h := (((complex_real_cast_deriv t).const_mul (a:ℂ)).mul_const q).const_sub (1:ℂ)
  unfold originFactor
  simpa only [mul_one, neg_mul] using h

theorem origin_factor_continuous (a : ℝ) (q : ℂ) :
    Continuous (originFactor a q) := by
  have h : Differentiable ℝ (originFactor a q) :=
    fun t => (origin_factor_deriv a q t).differentiableAt
  exact h.continuous

theorem polar_segment_continuous {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) :
    Continuous (polarSegment s a q) := by
  have hd : Continuous (fun t : ℝ => polarA a*t) :=
    continuous_const.mul continuous_id
  have hf (i : ι) : Continuous (fun t : ℝ =>
      (a:ℂ)+((polarA a*t:ℝ):ℂ)*q i) :=
    continuous_const.add ((Complex.continuous_ofReal.comp hd).mul continuous_const)
  exact continuous_finset_complex_prod s
    (fun i t => (a:ℂ)+((polarA a*t:ℝ):ℂ)*q i) (fun i _ => hf i)

theorem origin_segment_continuous {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) :
    Continuous (originSegment s a q) :=
  continuous_finset_complex_prod s
    (fun i => originFactor a (q i))
    (fun i _ => origin_factor_continuous a (q i))

private theorem origin_omit_continuous {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (i : ι) :
    Continuous (originOmit s a q i) :=
  continuous_finset_complex_prod (s.erase i)
    (fun j => originFactor a (q j))
    (fun j _ => origin_factor_continuous a (q j))

theorem origin_remainder_continuous {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) :
    Continuous (originRemainder s a q) := by
  have hsum : Continuous (fun t : ℝ =>
      ∑ i ∈ s, (q i)^2*originOmit s a q i t) :=
    continuous_finset_complex_sum s
      (fun i t => (q i)^2*originOmit s a q i t)
      (fun i _ => continuous_const.mul (origin_omit_continuous s a q i))
  exact Complex.continuous_ofReal.mul hsum

/-! ## Deriving the polar inequality -/

private theorem segment_norm_sq (z : ℂ) :
    ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm]
  change z.re*z.re+z.im*z.im = z.re^2+z.im^2
  ring

private theorem unit_norm_square_le (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖z‖^2 ≤ 1 := by
  have h := mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ 1+‖z‖ by positivity)
  nlinarith only [h]

theorem polar_ratio_norm_ge_one (a : ℝ) (z : ℂ)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ‖z‖ ≤ 1) (hza : (a:ℂ)-z ≠ 0) :
    1 ≤ ‖((1:ℂ)-(a:ℂ)*z)/((a:ℂ)-z)‖ := by
  have he :
      ‖(1:ℂ)-(a:ℂ)*z‖^2-‖(a:ℂ)-z‖^2 =
        (1-a^2)*(1-‖z‖^2) := by
    rw [segment_norm_sq ((1:ℂ)-(a:ℂ)*z),
      segment_norm_sq ((a:ℂ)-z), segment_norm_sq z]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] <;> ring
  have hA : 0 ≤ 1-a^2 := (polarA_pos a ha0 ha1).le
  have hp := mul_nonneg hA (sub_nonneg.mpr (unit_norm_square_le z hz))
  have hle : ‖(a:ℂ)-z‖ ≤ ‖(1:ℂ)-(a:ℂ)*z‖ := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h)
      (show 0 < ‖(a:ℂ)-z‖+‖(1:ℂ)-(a:ℂ)*z‖ by
        linarith only [h, norm_nonneg ((1:ℂ)-(a:ℂ)*z)])
    nlinarith only [he, hp, hh]
  have hd : 0 < ‖(a:ℂ)-z‖ := norm_pos_iff.mpr hza
  rw [Complex.norm_div]
  apply (le_div_iff₀ hd).2
  simpa only [one_mul] using hle

private theorem segment_one_le_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    (∀ i ∈ s, 1 ≤ v i) → 1 ≤ ∏ i ∈ s, v i := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert a s ha ih =>
    intro hv
    have ha' := hv a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => hv i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha]
    calc
      1 ≤ v a := ha'
      _ = v a*1 := by ring
      _ ≤ v a*(∏ i ∈ s, v i) :=
        mul_le_mul_of_nonneg_left hs' (by linarith only [ha'])

theorem polar_segment_norm_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a t : ℝ) (q : ι → ℂ) (u : ℂ)
    (hs : 0 < s.card) (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*u) :
    ‖polarSegment s a q t‖ ≤ (polarQ a u.re t)^((s.card:ℝ)/2) := by
  have h := affine_product_norm_le s q a (polarA a*t) u hs hq hsum
  have he : a^2+2*a*(polarA a*t)*u.re+(polarA a*t)^2 = polarQ a u.re t := by
    unfold polarQ
    ring
  rw [he] at h
  exact h

theorem polar_integral_bound_from_identity {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z q : ι → ℂ) (u : ℂ)
    (hs : 0 < s.card) (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hza : ∀ i ∈ s, (a:ℂ)-z i ≠ 0)
    (hsum : (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*u)
    (hid : (∏ i ∈ s, (((1:ℂ)-(a:ℂ)*z i)/((a:ℂ)-z i))) =
      ∫ t in (0:ℝ)..1, polarSegment s a q t) :
    1 ≤ polarIntegral (s.card:ℝ) a u.re := by
  have hp : 1 ≤ ‖∏ i ∈ s, (((1:ℂ)-(a:ℂ)*z i)/((a:ℂ)-z i))‖ := by
    rw [Complex.norm_prod]
    exact segment_one_le_prod s _
      (fun i hi => polar_ratio_norm_ge_one a (z i) ha0 ha1 (hz i hi) (hza i hi))
  have hf := (polar_segment_continuous s a q).norm
  have hquad : Continuous (polarQ a u.re) := by
    unfold polarQ
    fun_prop
  have hg : Continuous (fun t : ℝ => (polarQ a u.re t)^((s.card:ℝ)/2)) :=
    (Real.continuous_rpow_const (show 0 ≤ (s.card:ℝ)/2 by positivity)).comp hquad
  unfold polarIntegral
  calc
    (1:ℝ) ≤ ‖∏ i ∈ s, (((1:ℂ)-(a:ℂ)*z i)/((a:ℂ)-z i))‖ := hp
    _ = ‖∫ t in (0:ℝ)..1, polarSegment s a q t‖ := congrArg norm hid
    _ ≤ ∫ t in (0:ℝ)..1, ‖polarSegment s a q t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
      (fun t _ => polar_segment_norm_le s a t q u hs hq hsum)

/-! ## The differentiated origin product -/

private theorem origin_segment_split {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (i : ι) (hi : i ∈ s) (t : ℝ) :
    originSegment s a q t = originFactor a (q i) t*originOmit s a q i t := by
  unfold originSegment originOmit
  exact (Finset.mul_prod_erase s (fun j => originFactor a (q j) t) hi).symm

private theorem origin_sum_split {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (t : ℝ) :
    (∑ i ∈ s, q i*originOmit s a q i t) =
      (∑ i ∈ s, q i)*originSegment s a q t +
        (a:ℂ)*(t:ℂ)*(∑ i ∈ s, (q i)^2*originOmit s a q i t) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [origin_segment_split s a q i hi t]
  unfold originFactor
  ring

theorem origin_segment_deriv {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (t : ℝ) :
    HasDerivAt (originSegment s a q)
      (-((a:ℂ)*(∑ i ∈ s, q i))*originSegment s a q t -
        (a:ℂ)^2*originRemainder s a q t) t := by
  have h := hasDerivAt_finset_complex_prod s
    (fun i => originFactor a (q i)) (fun i => -(a:ℂ)*q i) t
    (fun i _ => origin_factor_deriv a (q i) t)
  change HasDerivAt (originSegment s a q)
    (∑ i ∈ s, (-(a:ℂ)*q i)*originOmit s a q i t) t at h
  have he :
      (∑ i ∈ s, (-(a:ℂ)*q i)*originOmit s a q i t) =
      -((a:ℂ)*(∑ i ∈ s, q i))*originSegment s a q t -
        (a:ℂ)^2*originRemainder s a q t := by
    calc
      _ = -(a:ℂ)*(∑ i ∈ s, q i*originOmit s a q i t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [origin_sum_split]
        unfold originRemainder
        ring
  rw [he] at h
  exact h

/-- The integrated derivative identity, without division by any factor of F. -/
theorem origin_integrated_derivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) :
    (1:ℂ) = originSegment s a q 1 +
      (a:ℂ)*(∑ i ∈ s, q i)*(∫ t in (0:ℝ)..1, originSegment s a q t) +
      (a:ℂ)^2*(∫ t in (0:ℝ)..1, originRemainder s a q t) := by
  let F : ℝ → ℂ := originSegment s a q
  let R : ℝ → ℂ := originRemainder s a q
  let c : ℂ := (a:ℂ)*(∑ i ∈ s, q i)
  have h1 : Continuous (fun t : ℝ => (-c)*F t) :=
    continuous_const.mul (origin_segment_continuous s a q)
  have h2 : Continuous (fun t : ℝ => (a:ℂ)^2*R t) :=
    continuous_const.mul (origin_remainder_continuous s a q)
  have hi : (∫ t in (0:ℝ)..1, ((-c)*F t-(a:ℂ)^2*R t)) = F 1-F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => origin_segment_deriv s a q t)
      ((h1.sub h2).intervalIntegrable 0 1)
  have hF0 : F 0 = 1 := by simp [F, originSegment, originFactor]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hF0] at hi
  change (1:ℂ) = F 1+c*(∫ t in (0:ℝ)..1, F t)+(a:ℂ)^2*(∫ t in (0:ℝ)..1, R t)
  calc
    (1:ℂ) = F 1-(F 1-1) := by ring
    _ = _ := by rw [← hi]; ring

/-! ## The integral norm of the remainder -/

theorem origin_remainder_norm_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a t : ℝ) (q : ι → ℂ) (u : ℂ)
    (hs : 0 < s.card) (ht : 0 ≤ t) (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*u) :
    ‖originRemainder s a q t‖ ≤
      (s.card:ℝ)*(t*(originBeta a u.re t)^(((s.card:ℝ)-1)/2)) := by
  have hO : (∑ i ∈ s, ∏ j ∈ s.erase i, ‖originFactor a (q j) t‖) ≤
      (s.card:ℝ)*(originBeta a u.re t)^(((s.card:ℝ)-1)/2) := by
    have h := affine_omitted_products_le s q 1 (-a*t) u hs hq hsum
    have he : (1:ℝ)^2+2*1*(-a*t)*u.re+(-a*t)^2 = originBeta a u.re t := by
      unfold originBeta
      ring
    rw [he] at h
    simpa [origin_factor_affine] using h
  have hS : ‖∑ i ∈ s, (q i)^2*originOmit s a q i t‖ ≤
      ∑ i ∈ s, ∏ j ∈ s.erase i, ‖originFactor a (q j) t‖ := by
    refine (norm_sum_le s (fun i => (q i)^2*originOmit s a q i t)).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    rw [Complex.norm_mul, Complex.norm_pow]
    unfold originOmit
    rw [Complex.norm_prod]
    have hn : 0 ≤ ∏ j ∈ s.erase i, ‖originFactor a (q j) t‖ :=
      Finset.prod_nonneg (fun j _ => norm_nonneg _)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (unit_norm_square_le (q i) (hq i hi)) hn
  unfold originRemainder
  rw [Complex.norm_mul, Complex.norm_of_nonneg ht]
  calc
    _ ≤ t*(∑ i ∈ s, ∏ j ∈ s.erase i, ‖originFactor a (q j) t‖) :=
      mul_le_mul_of_nonneg_left hS ht
    _ ≤ t*((s.card:ℝ)*(originBeta a u.re t)^(((s.card:ℝ)-1)/2)) :=
      mul_le_mul_of_nonneg_left hO ht
    _ = _ := by ring

theorem origin_remainder_integral_norm_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (u : ℂ)
    (hs : 0 < s.card) (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*u) :
    ‖∫ t in (0:ℝ)..1, originRemainder s a q t‖ ≤
      (s.card:ℝ)*(∫ t in (0:ℝ)..1,
        t*(originBeta a u.re t)^(((s.card:ℝ)-1)/2)) := by
  have hc1 : (1:ℝ) ≤ (s.card:ℝ) := by exact_mod_cast (show 1 ≤ s.card by omega)
  have hpow0 : 0 ≤ ((s.card:ℝ)-1)/2 := by linarith only [hc1]
  have hβ : Continuous (originBeta a u.re) := by
    unfold originBeta
    fun_prop
  have hp : Continuous (fun t : ℝ => (originBeta a u.re t)^(((s.card:ℝ)-1)/2)) :=
    (Real.continuous_rpow_const hpow0).comp hβ
  have hg : Continuous (fun t : ℝ => t*(originBeta a u.re t)^(((s.card:ℝ)-1)/2)) :=
    continuous_id.mul hp
  have hG : Continuous (fun t : ℝ =>
      (s.card:ℝ)*(t*(originBeta a u.re t)^(((s.card:ℝ)-1)/2))) :=
    continuous_const.mul hg
  have hf := (origin_remainder_continuous s a q).norm
  calc
    _ ≤ ∫ t in (0:ℝ)..1, ‖originRemainder s a q t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (0:ℝ)..1, (s.card:ℝ)*(t*(originBeta a u.re t)^(((s.card:ℝ)-1)/2)) :=
      intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
        (hf.intervalIntegrable 0 1) (hG.intervalIntegrable 0 1)
        (fun t ht => origin_remainder_norm_le s a t q u hs ht.1 hq hsum)
    _ = _ := by rw [intervalIntegral.integral_const_mul]

/-! ## The four algebraic identities and their contradiction -/

/-- Exactly the identities that must be supplied by the polynomial factorization.
The omitted-root cofactors do not divide by a possibly zero root. -/
structure PolarOriginIdentities {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z q : ι → ℂ) : Prop where
  polar_eq :
    (∏ i ∈ s, (((1:ℂ)-(a:ℂ)*z i)/((a:ℂ)-z i))) =
      ∫ t in (0:ℝ)..1, polarSegment s a q t
  origin_eq :
    (∫ t in (0:ℝ)..1, originSegment s a q t) =
      ((-1:ℂ)^s.card/(((s.card:ℝ):ℂ)+1))*joinedProd s z q
  endpoint_eq :
    originSegment s a q 1 =
      ((-1:ℂ)^s.card/(((s.card:ℝ):ℂ)+1))*
        (joinedProd s z q+(a:ℂ)*(∑ i ∈ s, rootCofactor s z q i))
  centroid_eq :
    (∑ i ∈ s, (1:ℂ)/(starRingEnd ℂ (q i))) +
      (((s.card:ℝ):ℂ)/(((s.card:ℝ):ℂ)+1))*
        (∑ i ∈ s, starRingEnd ℂ (z i)) =
      (a:ℂ)*((s.card:ℝ):ℂ)^2/(((s.card:ℝ):ℂ)+1)

def segmentMean {ι : Type*} (s : Finset ι) (q : ι → ℂ) : ℂ :=
  (∑ i ∈ s, q i)/((s.card:ℝ):ℂ)

theorem segment_mean_spec {ι : Type*} (s : Finset ι) (q : ι → ℂ)
    (hs : 0 < s.card) :
    (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*segmentMean s q := by
  have hr : (0:ℝ) < (s.card:ℝ) := by exact_mod_cast hs
  have hc : ((s.card:ℝ):ℂ) ≠ 0 := by
    intro h
    have h' : (s.card:ℝ) = 0 := by simpa using congrArg Complex.re h
    linarith only [hr, h']
  unfold segmentMean
  field_simp [hc] <;> ring

theorem origin_inequality_from_identities {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z q : ι → ℂ) (u : ℂ)
    (hm5 : 5 ≤ s.card) (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hq0 : ∀ i ∈ s, q i ≠ 0)
    (hsum : (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*u)
    (hid : PolarOriginIdentities s a z q) :
    (s.card:ℝ)*polarA a+a*u.re ≤
      (1-u.re^2)/(2*(s.card:ℝ))+originMoment (s.card:ℝ) a u.re := by
  let m : ℝ := (s.card:ℝ)
  let I : ℂ := ∫ t in (0:ℝ)..1, originSegment s a q t
  let R : ℂ := ∫ t in (0:ℝ)..1, originRemainder s a q t
  let B : ℝ := ∫ t in (0:ℝ)..1, t*(originBeta a u.re t)^((m-1)/2)
  let L : ℝ := 1+m*a^2-a*u.re+(1-u.re^2)/(2*m)
  have hs : 0 < s.card := by omega
  have hm : 5 ≤ m := by
    change (5:ℝ) ≤ (s.card:ℝ)
    exact_mod_cast hm5
  have hn : 0 < m+1 := by linarith only [hm]
  have hu := mean_q_norm_le_one s q u hs hq hsum
  have hτ : ‖(-1:ℂ)^s.card‖ = 1 := by rw [Complex.norm_pow]; simp
  have hL :
      ‖originSegment s a q 1+(a:ℂ)*(m:ℂ)*u*I‖ ≤ L/(m+1) :=
    origin_linear_bound_from_identities s m a z q u ((-1:ℂ)^s.card)
      I (originSegment s a q 1) hm ha0 ha1 hz hq hq0 hu hτ hsum
      hid.centroid_eq hid.origin_eq hid.endpoint_eq
  have hR : ‖R‖ ≤ m*B := origin_remainder_integral_norm_le s a q u hs hq hsum
  have hidentity :
      (1:ℂ) = (originSegment s a q 1+(a:ℂ)*(m:ℂ)*u*I)+(a:ℂ)^2*R := by
    have h := origin_integrated_derivative s a q
    rw [hsum] at h
    change (1:ℂ) = originSegment s a q 1+(a:ℂ)*((m:ℂ)*u)*I+(a:ℂ)^2*R at h
    calc
      (1:ℂ) = originSegment s a q 1+(a:ℂ)*((m:ℂ)*u)*I+(a:ℂ)^2*R := h
      _ = _ := by ring
  have hnorm : (1:ℝ) ≤
      ‖originSegment s a q 1+(a:ℂ)*(m:ℂ)*u*I‖+a^2*‖R‖ := by
    calc
      (1:ℝ) = ‖(1:ℂ)‖ := by simp
      _ = ‖(originSegment s a q 1+(a:ℂ)*(m:ℂ)*u*I)+(a:ℂ)^2*R‖ :=
        congrArg norm hidentity
      _ ≤ ‖originSegment s a q 1+(a:ℂ)*(m:ℂ)*u*I‖+‖(a:ℂ)^2*R‖ :=
        norm_add_le _ _
      _ = _ := by rw [Complex.norm_mul, Complex.norm_pow, Complex.norm_of_nonneg ha0.le]
  have hmain : (1:ℝ) ≤ L/(m+1)+a^2*(m*B) :=
    hnorm.trans (add_le_add hL (mul_le_mul_of_nonneg_left hR (sq_nonneg a)))
  have hmul := mul_le_mul_of_nonneg_left hmain hn.le
  have hcancel : (m+1)*(L/(m+1)) = L := by field_simp [ne_of_gt hn] <;> ring
  rw [mul_one, mul_add, hcancel] at hmul
  change m*(1-a^2)+a*u.re ≤ (1-u.re^2)/(2*m)+a^2*(m*(m+1))*B
  dsimp only [L] at hmul
  nlinarith only [hmul]

/-- The polynomial reduction: the root bounds and the four identities are
incompatible in every positive cardinality. -/
theorem finite_polar_origin_contradiction {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z q : ι → ℂ)
    (hs : 0 < s.card) (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hq0 : ∀ i ∈ s, q i ≠ 0) (hza : ∀ i ∈ s, (a:ℂ)-z i ≠ 0)
    (hid : PolarOriginIdentities s a z q) : False := by
  let u : ℂ := segmentMean s q
  have hsum : (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*u := segment_mean_spec s q hs
  have hu := mean_q_norm_le_one s q u hs hq hsum
  have hx : -1 ≤ u.re ∧ u.re ≤ 1 :=
    abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
  have hp := polar_integral_bound_from_identity s a z q u hs ha0 ha1 hz hq hza hsum hid.polar_eq
  have hm5 : 5 ≤ s.card := by
    by_contra! h
    exact (not_lt_of_ge hp)
      (polar_small_degree_lt_one s.card a u.re (by omega) (by omega) ha0 ha1 hx.1 hx.2)
  have ho := origin_inequality_from_identities s a z q u hm5 ha0 ha1 hz hq hq0 hsum hid
  exact analytical_polar_origin_incompatibility s.card a u.re
    (by omega) ha0 ha1 hx.1 hx.2 hp ho

end SendovProof

#print axioms SendovProof.polar_ratio_norm_ge_one
#print axioms SendovProof.polar_integral_bound_from_identity
#print axioms SendovProof.origin_integrated_derivative
#print axioms SendovProof.origin_remainder_integral_norm_le
#print axioms SendovProof.origin_inequality_from_identities
#print axioms SendovProof.finite_polar_origin_contradiction
