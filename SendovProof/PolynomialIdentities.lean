import SendovProof.SegmentEstimates

open Polynomial MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace SendovProof

set_option autoImplicit false
set_option maxHeartbeats 5000000

/-! ## Cardinalities and polynomial products -/

def rootCountC {ι : Type*} (s : Finset ι) : ℂ :=
  ((s.card:ℝ):ℂ)

def rootDegreeC {ι : Type*} (s : Finset ι) : ℂ :=
  rootCountC s+1

theorem rootCountC_eq_natCast {ι : Type*}
    (s : Finset ι) :
    rootCountC s = (s.card:ℂ) := by
  unfold rootCountC
  push_cast <;> rfl

private theorem real_cast_ne_zero
    (a : ℝ) (ha : a ≠ 0) :
    (a:ℂ) ≠ 0 := by
  intro h
  apply ha
  simpa using congrArg Complex.re h

theorem rootDegreeC_norm {ι : Type*} (s : Finset ι) :
    ‖rootDegreeC s‖ = (s.card : ℝ) + 1 := by
  have hn : (0 : ℝ) ≤ (s.card : ℝ) + 1 := by
    positivity
  have hc : rootDegreeC s =
      (((s.card : ℝ) + 1 : ℝ) : ℂ) := by
    simp only [rootDegreeC, rootCountC] <;>
      push_cast <;> ring
  rw [hc, Complex.norm_of_nonneg hn]

theorem rootDegreeC_ne_zero {ι : Type*}
    (s : Finset ι) :
    rootDegreeC s ≠ 0 := by
  intro h
  have hn := rootDegreeC_norm s
  rw [h, norm_zero] at hn
  have hp : (0:ℝ) < (s.card:ℝ)+1 := by positivity
  linarith only [hn, hp]

def rootPolynomial {ι : Type*}
    (s : Finset ι) (z : ι → ℂ) : Polynomial ℂ :=
  ∏ i ∈ s, (X-C (z i))

def rootedPolynomial {ι : Type*}
    (s : Finset ι) (A : ℂ) (z : ι → ℂ) :
    Polynomial ℂ :=
  (X-C A)*rootPolynomial s z

abbrev DerivativeFactorization {ι : Type*}
    (s : Finset ι) (A : ℂ) (z w : ι → ℂ) : Prop :=
  (rootedPolynomial s A z).derivative =
    C (rootDegreeC s)*rootPolynomial s w

theorem rootPolynomial_monic {ι : Type*}
    (s : Finset ι) (z : ι → ℂ) :
    (rootPolynomial s z).Monic := by
  unfold rootPolynomial
  exact Polynomial.monic_prod_of_monic s _
    (fun i _ => Polynomial.monic_X_sub_C (z i))

theorem rootedPolynomial_monic {ι : Type*}
    (s : Finset ι) (A : ℂ) (z : ι → ℂ) :
    (rootedPolynomial s A z).Monic :=
  (Polynomial.monic_X_sub_C A).mul
    (rootPolynomial_monic s z)

theorem rootPolynomial_natDegree
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) :
    (rootPolynomial s z).natDegree = s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp [rootPolynomial]
  | @insert i s hi ih =>
    have he :
        rootPolynomial (insert i s) z =
          (X-C (z i))*rootPolynomial s z := by
      simp only [rootPolynomial, Finset.prod_insert hi]
    rw [he,
      Polynomial.natDegree_mul
        (Polynomial.monic_X_sub_C (z i)).ne_zero
        (rootPolynomial_monic s z).ne_zero,
      Polynomial.natDegree_X_sub_C, ih]
    have hc : (insert i s).card = s.card+1 := by
      simp [hi]
    rw [hc]
    omega

theorem rootedPolynomial_natDegree
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z : ι → ℂ) :
    (rootedPolynomial s A z).natDegree = s.card+1 := by
  unfold rootedPolynomial
  rw [Polynomial.natDegree_mul
    (Polynomial.monic_X_sub_C A).ne_zero
    (rootPolynomial_monic s z).ne_zero,
    Polynomial.natDegree_X_sub_C,
    rootPolynomial_natDegree]
  omega

theorem rootPolynomial_nextCoeff
    {ι : Type*}
    (s : Finset ι) (z : ι → ℂ) :
    (rootPolynomial s z).nextCoeff =
      -(∑ i ∈ s, z i) := by
  unfold rootPolynomial
  rw [Polynomial.Monic.nextCoeff_prod s
    (fun i => X-C (z i))
    (fun i _ => Polynomial.monic_X_sub_C (z i))]
  simp [Polynomial.nextCoeff_X_sub_C,
    Finset.sum_neg_distrib]

theorem rootedPolynomial_nextCoeff
    {ι : Type*}
    (s : Finset ι) (A : ℂ) (z : ι → ℂ) :
    (rootedPolynomial s A z).nextCoeff =
      -(A+∑ i ∈ s, z i) := by
  unfold rootedPolynomial
  rw [(Polynomial.monic_X_sub_C A).nextCoeff_mul
      (rootPolynomial_monic s z),
    Polynomial.nextCoeff_X_sub_C,
    rootPolynomial_nextCoeff]
  ring

theorem rootPolynomial_eval
    {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) (x : ℂ) :
    (rootPolynomial s z).eval x =
      ∏ i ∈ s, (x-z i) := by
  unfold rootPolynomial
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

theorem rootedPolynomial_eval
    {ι : Type*} (s : Finset ι)
    (A : ℂ) (z : ι → ℂ) (x : ℂ) :
    (rootedPolynomial s A z).eval x =
      (x-A)*(∏ i ∈ s, (x-z i)) := by
  simp only [rootedPolynomial, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, rootPolynomial_eval]

theorem rootPolynomial_derivative
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) :
    (rootPolynomial s z).derivative =
      ∑ i ∈ s, rootPolynomial (s.erase i) z := by
  unfold rootPolynomial
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert j s hj ih =>
    have hsum :=
      weighted_omitted_sum_insert s j
        (fun i => (X : Polynomial ℂ) - C (z i))
        (fun _ => (1 : Polynomial ℂ)) hj
    have hlin :
        Polynomial.derivative
          ((X : Polynomial ℂ) - C (z j)) = 1 := by
      simp
    rw [Finset.prod_insert hj,
      Polynomial.derivative_mul, hlin, ih]
    simpa only [one_mul] using hsum.symm

theorem rootPolynomial_derivative_eval
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) (x : ℂ) :
    (rootPolynomial s z).derivative.eval x =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (x-z j) := by
  rw [rootPolynomial_derivative]
  change (Polynomial.evalRingHom x)
    (∑ i ∈ s, rootPolynomial (s.erase i) z) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact rootPolynomial_eval (s.erase i) z x

theorem rootedPolynomial_derivative_eval
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z : ι → ℂ) (x : ℂ) :
    (rootedPolynomial s A z).derivative.eval x =
      (∏ i ∈ s, (x-z i)) +
        (x-A)*(∑ i ∈ s,
          ∏ j ∈ s.erase i, (x-z j)) := by
  simp only [rootedPolynomial,
    Polynomial.derivative_mul,
    Polynomial.derivative_X_sub_C, one_mul,
    Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, rootPolynomial_eval,
    rootPolynomial_derivative_eval]

/-! ## Integration along a complex segment -/

theorem polynomial_segment_integral
    (P : Polynomial ℂ) (A b : ℂ) :
    P.eval b-P.eval A =
      (b-A)*(∫ t in (0:ℝ)..1,
        P.derivative.eval (A+(t:ℂ)*(b-A))) := by
  let H : Polynomial ℂ := C A+C (b-A)*X
  let G : Polynomial ℂ := P.comp H
  have hHe (t : ℂ) :
      H.eval t = A+t*(b-A) := by
    simp [H, Polynomial.eval_add,
      Polynomial.eval_mul] <;> ring
  have hHd : H.derivative = C (b-A) := by
    simp [H, Polynomial.derivative_add,
      Polynomial.derivative_C_mul_X]
  have hGe (t : ℂ) :
      G.eval t = P.eval (A+t*(b-A)) := by
    dsimp only [G]
    rw [Polynomial.eval_comp, hHe]
  have hGd (t : ℂ) :
      G.derivative.eval t =
        (b-A)*P.derivative.eval (A+t*(b-A)) := by
    dsimp only [G]
    rw [Polynomial.derivative_comp, hHd,
      Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hHe]
  have hcD : Differentiable ℂ
      (fun x : ℂ => G.derivative.eval x) :=
    fun x =>
      (Polynomial.hasDerivAt G.derivative x).differentiableAt
  have hc : Continuous
      (fun t : ℝ => G.derivative.eval (t:ℂ)) :=
    hcD.continuous.comp Complex.continuous_ofReal
  have hi :
      (∫ t in (0:ℝ)..1, G.derivative.eval (t:ℂ)) =
        G.eval ((1:ℝ):ℂ)-G.eval ((0:ℝ):ℂ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (G.hasDerivAt (t:ℂ)).comp_ofReal)
      (hc.intervalIntegrable 0 1)
  have he :
      (fun t : ℝ => G.derivative.eval (t:ℂ)) =
      (fun t : ℝ =>
        (b-A)*P.derivative.eval
          (A+(t:ℂ)*(b-A))) :=
    funext (fun t => hGd (t:ℂ))
  rw [he, intervalIntegral.integral_const_mul,
    hGe, hGe] at hi
  have h1 : A+((1:ℝ):ℂ)*(b-A) = b := by
    push_cast <;> ring
  have h0 : A+((0:ℝ):ℂ)*(b-A) = A := by simp
  rw [h1, h0] at hi
  exact hi.symm

/-! ## Reciprocal critical points and normalized products -/

def reciprocalCritical {ι : Type*}
    (A : ℂ) (w : ι → ℂ) (i : ι) : ℂ :=
  (A-w i)⁻¹

def normalizedSegment {ι : Type*}
    (s : Finset ι) (A b : ℂ)
    (q : ι → ℂ) (t : ℝ) : ℂ :=
  ∏ i ∈ s, ((1:ℂ)+(t:ℂ)*(b-A)*q i)

theorem weighted_derivative_identity
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z w : ι → ℂ)
    (hd : DerivativeFactorization s A z w)
    (haw : ∀ i ∈ s, A-w i ≠ 0)
    (x : ℂ) :
    (rootedPolynomial s A z).derivative.eval x *
      (∏ i ∈ s, reciprocalCritical A w i) =
    rootDegreeC s *
      (∏ i ∈ s,
        ((1:ℂ)+(x-A)*reciprocalCritical A w i)) := by
  rw [hd, Polynomial.eval_mul,
    Polynomial.eval_C, rootPolynomial_eval]
  calc
    _ = rootDegreeC s *
        (∏ i ∈ s, (x-w i)*reciprocalCritical A w i) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      unfold reciprocalCritical
      field_simp [haw i hi] <;> ring

theorem weighted_product_identity
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z w : ι → ℂ)
    (hd : DerivativeFactorization s A z w)
    (haw : ∀ i ∈ s, A-w i ≠ 0) :
    (∏ i ∈ s, (A-z i)) *
      (∏ i ∈ s, reciprocalCritical A w i) =
      rootDegreeC s := by
  have h := weighted_derivative_identity s A z w hd haw A
  rw [rootedPolynomial_derivative_eval] at h
  simpa using h

theorem other_root_differences_ne_zero
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z w : ι → ℂ)
    (hd : DerivativeFactorization s A z w)
    (haw : ∀ i ∈ s, A-w i ≠ 0) :
    ∀ i ∈ s, A-z i ≠ 0 := by
  intro i hi hz
  have h := weighted_product_identity s A z w hd haw
  rw [← Finset.mul_prod_erase s
    (fun j => A-z j) hi] at h
  simp only [hz, zero_mul] at h
  exact rootDegreeC_ne_zero s h.symm

theorem weighted_segment_identity
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z w : ι → ℂ)
    (hd : DerivativeFactorization s A z w)
    (haw : ∀ i ∈ s, A-w i ≠ 0)
    (b : ℂ) :
    (rootedPolynomial s A z).eval b *
      (∏ i ∈ s, reciprocalCritical A w i) =
    (b-A)*rootDegreeC s *
      (∫ t in (0:ℝ)..1,
        normalizedSegment s A b
          (reciprocalCritical A w) t) := by
  let P : Polynomial ℂ := rootedPolynomial s A z
  let q : ι → ℂ := reciprocalCritical A w
  let Q : ℂ := ∏ i ∈ s, q i
  have hroot : P.eval A = 0 := by
    simp [P, rootedPolynomial_eval]
  have h := polynomial_segment_integral P A b
  rw [hroot, sub_zero] at h
  change P.eval b*Q =
    (b-A)*rootDegreeC s *
      (∫ t in (0:ℝ)..1,
        normalizedSegment s A b q t)
  calc
    _ = (b-A)*(Q*(∫ t in (0:ℝ)..1,
        P.derivative.eval (A+(t:ℂ)*(b-A)))) := by
      rw [h]
      ring
    _ = (b-A)*(∫ t in (0:ℝ)..1,
        Q*P.derivative.eval (A+(t:ℂ)*(b-A))) := by
      rw [intervalIntegral.integral_const_mul]
    _ = (b-A)*(∫ t in (0:ℝ)..1,
        rootDegreeC s*normalizedSegment s A b q t) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      calc
        _ = P.derivative.eval (A+(t:ℂ)*(b-A))*Q := by
          ring
        _ = rootDegreeC s *
            (∏ i ∈ s, ((1:ℂ)+
              (A+(t:ℂ)*(b-A)-A)*q i)) :=
          weighted_derivative_identity s A z w hd haw _
        _ = _ := by
          unfold normalizedSegment
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      ring

/-! ## The centroid identity from the coefficients -/

theorem rooted_derivative_centroid
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z w : ι → ℂ)
    (hs : 0 < s.card)
    (hd : DerivativeFactorization s A z w) :
    rootCountC s*(A+∑ i ∈ s, z i) =
      rootDegreeC s*(∑ i ∈ s, w i) := by
  have hpdeg : 0 < (rootedPolynomial s A z).natDegree := by
    rw [rootedPolynomial_natDegree]
    omega
  have hwdeg : 0 < (rootPolynomial s w).natDegree := by
    rw [rootPolynomial_natDegree]
    exact hs
  have hp := rootedPolynomial_nextCoeff s A z
  rw [Polynomial.nextCoeff_of_natDegree_pos hpdeg,
    rootedPolynomial_natDegree] at hp
  have hp' :
      (rootedPolynomial s A z).coeff s.card =
        -(A+∑ i ∈ s, z i) := by
    simpa using hp
  have hw := rootPolynomial_nextCoeff s w
  rw [Polynomial.nextCoeff_of_natDegree_pos hwdeg,
    rootPolynomial_natDegree] at hw
  have hk : s.card-1+1 = s.card := by omega
  have hcast :
      ((s.card-1:ℕ):ℂ)+1 = (s.card:ℂ) := by
    calc
      _ = ((s.card-1+1:ℕ):ℂ) := by
        push_cast <;> rfl
      _ = _ := by rw [hk]
  have h :
      (rootedPolynomial s A z).derivative.coeff (s.card - 1) =
        (C (rootDegreeC s) * rootPolynomial s w).coeff
          (s.card - 1) := by
    exact congrArg
      (fun p : Polynomial ℂ => p.coeff (s.card - 1)) hd
  rw [Polynomial.coeff_derivative, hk, hp',
    Polynomial.coeff_C_mul, hw, hcast] at h
  rw [rootCountC_eq_natCast]
  linear_combination -h

theorem centroid_reciprocal_identity
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z w : ι → ℂ)
    (hs : 0 < s.card)
    (hd : DerivativeFactorization s (a:ℂ) z w) :
    (∑ i ∈ s, (1:ℂ)/
      (starRingEnd ℂ (reciprocalCritical (a:ℂ) w i))) +
      (rootCountC s/rootDegreeC s) *
        (∑ i ∈ s, starRingEnd ℂ (z i)) =
      (a:ℂ)*(rootCountC s)^2/rootDegreeC s := by
  let m : ℂ := rootCountC s
  let n : ℂ := rootDegreeC s
  let Z : ℂ := ∑ i ∈ s, starRingEnd ℂ (z i)
  let W : ℂ := ∑ i ∈ s, starRingEnd ℂ (w i)
  have hn : n ≠ 0 := rootDegreeC_ne_zero s
  have hc : m*((a:ℂ)+Z) = n*W := by
    have hh := congrArg
      (fun x : ℂ => starRingEnd ℂ x)
      (rooted_derivative_centroid s (a:ℂ) z w hs hd)
    simpa [m, n, Z, W, rootCountC, rootDegreeC,
      map_add, map_mul, map_sum] using hh
  have hsum :
      (∑ i ∈ s, (1:ℂ)/
        (starRingEnd ℂ (reciprocalCritical (a:ℂ) w i))) =
      m*(a:ℂ)-W := by
    calc
      _ = ∑ i ∈ s, ((a:ℂ)-starRingEnd ℂ (w i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [reciprocalCritical, one_div, map_inv₀]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const]
        simp [m, W, rootCountC_eq_natCast, nsmul_eq_mul]
  change (∑ i ∈ s, (1:ℂ)/
      (starRingEnd ℂ (reciprocalCritical (a:ℂ) w i))) +
      (m/n)*Z = (a:ℂ)*m^2/n
  rw [hsum]
  apply mul_right_cancel₀ hn
  calc
    _ = n*(m*(a:ℂ)-W)+m*Z := by
      field_simp [hn] <;> ring
    _ = n*m*(a:ℂ)-n*W+m*Z := by ring
    _ = n*m*(a:ℂ)-m*((a:ℂ)+Z)+m*Z := by
      rw [← hc]
    _ = (a:ℂ)*m^2 := by
      dsimp only [m, n, rootDegreeC]
      ring
    _ = _ := by field_simp [hn] <;> ring

/-! ## The two origin identities -/

private theorem prod_neg_factors
    {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    (∏ i ∈ s, -v i) =
      (-1:ℂ)^s.card*(∏ i ∈ s, v i) := by
  calc
    _ = ∏ i ∈ s, (-1:ℂ)*v i := by
      apply Finset.prod_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem origin_integral_from_factorization
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z w : ι → ℂ)
    (ha0 : 0 < a)
    (hd : DerivativeFactorization s (a:ℂ) z w)
    (haw : ∀ i ∈ s, (a:ℂ)-w i ≠ 0) :
    (∫ t in (0:ℝ)..1,
      originSegment s a (reciprocalCritical (a:ℂ) w) t) =
    ((-1:ℂ)^s.card/rootDegreeC s)*
      joinedProd s z (reciprocalCritical (a:ℂ) w) := by
  let A : ℂ := (a:ℂ)
  let q : ι → ℂ := reciprocalCritical A w
  let Q : ℂ := ∏ i ∈ s, q i
  let τ : ℂ := (-1:ℂ)^s.card
  let I : ℂ := ∫ t in (0:ℝ)..1, originSegment s a q t
  have haC : A ≠ 0 :=
    real_cast_ne_zero a (ne_of_gt ha0)
  have hn := rootDegreeC_ne_zero s
  have hseg :
      normalizedSegment s A 0 q = originSegment s a q := by
    funext t
    unfold normalizedSegment originSegment originFactor
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [A]
    ring
  have h := weighted_segment_identity s A z w hd haw 0
  change (rootedPolynomial s A z).eval 0*Q =
      (0-A)*rootDegreeC s *
        (∫ t in (0:ℝ)..1, normalizedSegment s A 0 q t) at h
  rw [hseg] at h
  have hp :
      (rootedPolynomial s A z).eval 0*Q =
        (-A)*τ*joinedProd s z q := by
    rw [rootedPolynomial_eval]
    simp only [zero_sub, prod_neg_factors s z]
    unfold joinedProd
    dsimp only [Q, τ]
    ring
  rw [hp, zero_sub] at h
  have hcancel : τ*joinedProd s z q = rootDegreeC s*I :=
    mul_left_cancel₀ (neg_ne_zero.mpr haC)
      (by simpa only [mul_assoc] using h)
  change I = (τ/rootDegreeC s)*joinedProd s z q
  calc
    _ = (rootDegreeC s*I)/rootDegreeC s := by
      field_simp [hn] <;> ring
    _ = _ := by rw [← hcancel]; ring

theorem origin_endpoint_from_factorization
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z w : ι → ℂ)
    (hd : DerivativeFactorization s (a:ℂ) z w)
    (haw : ∀ i ∈ s, (a:ℂ)-w i ≠ 0) :
    originSegment s a (reciprocalCritical (a:ℂ) w) 1 =
      ((-1:ℂ)^s.card/rootDegreeC s)*
        (joinedProd s z (reciprocalCritical (a:ℂ) w) +
          (a:ℂ)*(∑ i ∈ s,
            rootCofactor s z (reciprocalCritical (a:ℂ) w) i)) := by
  let A : ℂ := (a:ℂ)
  let q : ι → ℂ := reciprocalCritical A w
  let Q : ℂ := ∏ i ∈ s, q i
  let Z : ℂ := ∏ i ∈ s, z i
  let S : ℂ := ∑ i ∈ s, ∏ j ∈ s.erase i, z j
  let τ : ℂ := (-1:ℂ)^s.card
  have hn := rootDegreeC_ne_zero s
  have hneg (i : ι) (hi : i ∈ s) :
      (-A)*(∏ j ∈ s.erase i, -z j) =
        τ*A*(∏ j ∈ s.erase i, z j) := by
    have hsign :
        (-1:ℂ)*(-1:ℂ)^(s.erase i).card = τ := by
      simpa only [Finset.prod_const, τ] using
        Finset.mul_prod_erase s (fun _ => (-1:ℂ)) hi
    rw [prod_neg_factors]
    calc
      _ = ((-1:ℂ)*(-1:ℂ)^(s.erase i).card) *
          A*(∏ j ∈ s.erase i, z j) := by ring
      _ = _ := by rw [hsign]
  have hsum :
      (-A)*(∑ i ∈ s, ∏ j ∈ s.erase i, -z j) =
        τ*A*S := by
    dsimp only [S]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact hneg i hi
  have hp :
      (rootedPolynomial s A z).derivative.eval 0 =
        τ*(Z+A*S) := by
    rw [rootedPolynomial_derivative_eval]
    simp only [zero_sub]
    rw [prod_neg_factors s z, hsum]
    change τ*Z+τ*A*S = τ*(Z+A*S)
    ring
  have hSQ :
      S*Q = ∑ i ∈ s, rootCofactor s z q i := by
    dsimp only [S, Q, rootCofactor]
    rw [Finset.sum_mul]
  have hF :
      (∏ i ∈ s, ((1:ℂ)+(0-A)*q i)) =
        originSegment s a q 1 := by
    unfold originSegment originFactor
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [A]
    push_cast <;> ring
  have h := weighted_derivative_identity s A z w hd haw 0
  change (rootedPolynomial s A z).derivative.eval 0*Q =
    rootDegreeC s*(∏ i ∈ s, ((1:ℂ)+(0-A)*q i)) at h
  rw [hp, hF] at h
  have he :
      rootDegreeC s*originSegment s a q 1 =
        τ*(joinedProd s z q+
          A*(∑ i ∈ s, rootCofactor s z q i)) := by
    calc
      _ = τ*(Z+A*S)*Q := h.symm
      _ = τ*(Z*Q+A*(S*Q)) := by ring
      _ = _ := by rw [hSQ] <;> rfl
  change originSegment s a q 1 =
    (τ/rootDegreeC s)*
      (joinedProd s z q+A*(∑ i ∈ s, rootCofactor s z q i))
  calc
    _ = (rootDegreeC s*originSegment s a q 1)/
        rootDegreeC s := by
      field_simp [hn] <;> ring
    _ = _ := by rw [he]; ring

/-! ## The polar identity -/

theorem polar_integral_from_factorization
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z w : ι → ℂ)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hd : DerivativeFactorization s (a:ℂ) z w)
    (haw : ∀ i ∈ s, (a:ℂ)-w i ≠ 0) :
    (∏ i ∈ s, (((1:ℂ)-(a:ℂ)*z i)/((a:ℂ)-z i))) =
      ∫ t in (0:ℝ)..1,
        polarSegment s a (reciprocalCritical (a:ℂ) w) t := by
  let A : ℂ := (a:ℂ)
  let b : ℂ := A⁻¹
  let q : ι → ℂ := reciprocalCritical A w
  let Q : ℂ := ∏ i ∈ s, q i
  let D : ℂ := ∏ i ∈ s, (A-z i)
  let T : ℂ := ∫ t in (0:ℝ)..1, polarSegment s a q t
  have haC : A ≠ 0 :=
    real_cast_ne_zero a (ne_of_gt ha0)
  have hn := rootDegreeC_ne_zero s
  have hAb : A*(b-A) = (polarA a:ℂ) := by
    have hcast : (polarA a:ℂ) = 1-A^2 := by
      unfold polarA
      dsimp only [A]
      push_cast <;> ring
    rw [hcast]
    dsimp only [b]
    field_simp [haC] <;> ring
  have hbA : b-A ≠ 0 := by
    intro h
    have hpos := polarA_pos a ha0 ha1
    have hne := real_cast_ne_zero (polarA a) (ne_of_gt hpos)
    apply hne
    rw [← hAb, h, mul_zero]
  have hNum :
      (∏ i ∈ s, ((1:ℂ)-A*z i)) =
        A^s.card*(∏ i ∈ s, (b-z i)) := by
    calc
      _ = ∏ i ∈ s, A*(b-z i) := by
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [b]
        field_simp [haC] <;> ring
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hSeg (t : ℝ) :
      polarSegment s a q t =
        A^s.card*normalizedSegment s A b q t := by
    unfold polarSegment normalizedSegment
    calc
      _ = ∏ i ∈ s, A*((1:ℂ)+(t:ℂ)*(b-A)*q i) := by
        apply Finset.prod_congr rfl
        intro i _
        change A+((polarA a*t:ℝ):ℂ)*q i = _
        calc
          _ = A+(t:ℂ)*(polarA a:ℂ)*q i := by
            push_cast <;> ring
          _ = _ := by rw [← hAb]; ring
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hT :
      T = A^s.card *
        (∫ t in (0:ℝ)..1, normalizedSegment s A b q t) := by
    dsimp only [T]
    have he :
        (fun t : ℝ => polarSegment s a q t) =
        (fun t : ℝ => A^s.card*normalizedSegment s A b q t) :=
      funext hSeg
    rw [he, intervalIntegral.integral_const_mul]
  have h := weighted_segment_identity s A z w hd haw b
  change (rootedPolynomial s A z).eval b*Q =
      (b-A)*rootDegreeC s *
        (∫ t in (0:ℝ)..1, normalizedSegment s A b q t) at h
  rw [rootedPolynomial_eval] at h
  have hcancel :
      (∏ i ∈ s, (b-z i))*Q = rootDegreeC s *
        (∫ t in (0:ℝ)..1, normalizedSegment s A b q t) :=
    mul_left_cancel₀ hbA (by simpa only [mul_assoc] using h)
  have hweighted :
      (∏ i ∈ s, ((1:ℂ)-A*z i))*Q = rootDegreeC s*T := by
    rw [hNum, hT]
    calc
      _ = A^s.card*((∏ i ∈ s, (b-z i))*Q) := by ring
      _ = _ := by rw [hcancel]; ring
  have hDQ : D*Q = rootDegreeC s :=
    weighted_product_identity s A z w hd haw
  have hD0 : D ≠ 0 := by
    intro h
    have hh := hDQ
    rw [h, zero_mul] at hh
    exact hn hh.symm
  have hQ0 : Q ≠ 0 := by
    intro h
    have hh := hDQ
    rw [h, mul_zero] at hh
    exact hn hh.symm
  have hza := other_root_differences_ne_zero s A z w hd haw
  have hnumEq :
      (∏ i ∈ s, ((1:ℂ)-A*z i)) = T*D := by
    apply mul_right_cancel₀ hQ0
    calc
      _ = rootDegreeC s*T := hweighted
      _ = _ := by rw [← hDQ]; ring
  have hrat :
      (∏ i ∈ s, (((1:ℂ)-A*z i)/(A-z i)))*D =
        ∏ i ∈ s, ((1:ℂ)-A*z i) := by
    dsimp only [D]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    field_simp [hza i hi] <;> ring
  change (∏ i ∈ s, (((1:ℂ)-A*z i)/(A-z i))) = T
  exact mul_right_cancel₀ hD0 (hrat.trans hnumEq)

/-! ## Assembly of the identities -/

theorem polar_origin_identities_of_factorization
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z w : ι → ℂ)
    (hs : 0 < s.card)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hd : DerivativeFactorization s (a:ℂ) z w)
    (haw : ∀ i ∈ s, (a:ℂ)-w i ≠ 0) :
    PolarOriginIdentities s a z
      (reciprocalCritical (a:ℂ) w) :=
  ⟨polar_integral_from_factorization s a z w ha0 ha1 hd haw,
    origin_integral_from_factorization s a z w ha0 hd haw,
    origin_endpoint_from_factorization s a z w hd haw,
    centroid_reciprocal_identity s a z w hs hd⟩

/-! ## Strict Sendov for a factorized polynomial at a real interior zero -/

theorem strict_sendov_factorized_real
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z w : ι → ℂ)
    (hs : 0 < s.card)
    (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (hd : DerivativeFactorization s (a:ℂ) z w) :
    ∃ i ∈ s, ‖w i-(a:ℂ)‖ < 1 := by
  by_contra! h
  have hdist : ∀ i ∈ s, 1 ≤ ‖(a:ℂ)-w i‖ := by
    intro i hi
    rw [norm_sub_rev]
    exact h i hi
  have haw : ∀ i ∈ s, (a:ℂ)-w i ≠ 0 := by
    intro i hi he
    have hh := hdist i hi
    rw [he, norm_zero] at hh
    norm_num at hh
  let q : ι → ℂ := reciprocalCritical (a:ℂ) w
  have hq : ∀ i ∈ s, ‖q i‖ ≤ 1 := by
    intro i hi
    dsimp only [q, reciprocalCritical]
    rw [norm_inv, ← one_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (haw i hi))).2
    simpa using hdist i hi
  have hq0 : ∀ i ∈ s, q i ≠ 0 :=
    fun i hi => inv_ne_zero (haw i hi)
  by_cases hzero : a = 0
  · have hJ :
        joinedProd s (fun i => (a:ℂ)-z i) q =
          rootDegreeC s := by
      unfold joinedProd
      exact weighted_product_identity s (a:ℂ) z w hd haw
    have hz' : ∀ i ∈ s, ‖(a:ℂ)-z i‖ ≤ 1 := by
      intro i hi
      rw [hzero]
      simpa using hz i hi
    have hb :=
      joined_prod_norm_le_one s (fun i => (a:ℂ)-z i) q hz' hq
    rw [hJ, rootDegreeC_norm] at hb
    have hsR : (0:ℝ) < (s.card:ℝ) := by
      exact_mod_cast hs
    linarith only [hb, hsR]
  · have haPos : 0 < a :=
      lt_of_le_of_ne ha0 (Ne.symm hzero)
    exact finite_polar_origin_contradiction
      s a z q hs haPos ha1 hz hq hq0
      (other_root_differences_ne_zero s (a:ℂ) z w hd haw)
      (polar_origin_identities_of_factorization
        s a z w hs haPos ha1 hd haw)

end SendovProof

#print axioms SendovProof.polynomial_segment_integral
#print axioms SendovProof.weighted_segment_identity
#print axioms SendovProof.rooted_derivative_centroid
#print axioms SendovProof.centroid_reciprocal_identity
#print axioms SendovProof.origin_integral_from_factorization
#print axioms SendovProof.origin_endpoint_from_factorization
#print axioms SendovProof.polar_integral_from_factorization
#print axioms SendovProof.polar_origin_identities_of_factorization
#print axioms SendovProof.strict_sendov_factorized_real