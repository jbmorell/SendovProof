import SendovProof.ProductDefect

open scoped BigOperators

noncomputable section

namespace SendovProof

set_option autoImplicit false
set_option maxHeartbeats 2000000

def joinedProd {ι : Type*}
    (s : Finset ι) (z q : ι → ℂ) : ℂ :=
  (∏ j ∈ s, z j) * (∏ j ∈ s, q j)

def rootCofactor {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z q : ι → ℂ) (i : ι) : ℂ :=
  (∏ j ∈ s.erase i, z j) * (∏ j ∈ s, q j)

private theorem complex_prod_norm_le_one
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℂ)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ‖∏ i ∈ s, v i‖ ≤ 1 := by
  rw [Complex.norm_prod]
  exact product_le_one_of_bounds s
    (fun i => ‖v i‖)
    (fun i _ => norm_nonneg (v i)) hv

theorem joined_prod_norm_le_one
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z q : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1) :
    ‖joinedProd s z q‖ ≤ 1 := by
  unfold joinedProd
  rw [Complex.norm_mul]
  have hz' := complex_prod_norm_le_one s z hz
  have hq' := complex_prod_norm_le_one s q hq
  exact
    (mul_le_mul_of_nonneg_right hz'
      (norm_nonneg _)).trans (by simpa using hq')

private theorem two_unit_defects
    (s t : ℝ) (hs : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-s^2)*t+s*(1-t^2) ≤ 1-(s*t)^2 := by
  have hst : s*t ≤ 1 := calc
    s*t ≤ 1*t := mul_le_mul_of_nonneg_right hs ht0
    _ ≤ 1 := by simpa using ht1
  have hp :=
    mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hs)
        (sub_nonneg.mpr ht1))
      (sub_nonneg.mpr hst)
  nlinarith only [hp]

theorem joined_product_defect_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z q : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hq0 : ∀ i ∈ s, q i ≠ 0) :
    (∑ i ∈ s,
      ‖rootCofactor s z q i -
        joinedProd s z q * (starRingEnd ℂ (z i))‖)
      +
    (∑ i ∈ s,
      ‖joinedProd s z q * q i -
        joinedProd s z q / (starRingEnd ℂ (q i))‖)
      ≤ 1-‖joinedProd s z q‖^2 := by
  let Z : ℂ := ∏ j ∈ s, z j
  let Q : ℂ := ∏ j ∈ s, q j
  have hZN : ‖Z‖ ≤ 1 :=
    complex_prod_norm_le_one s z hz
  have hQN : ‖Q‖ ≤ 1 :=
    complex_prod_norm_le_one s q hq
  have hzEq :
      (∑ i ∈ s,
        ‖rootCofactor s z q i -
          joinedProd s z q * (starRingEnd ℂ (z i))‖)
      =
      (∑ i ∈ s,
        ‖(∏ j ∈ s.erase i, z j) -
          Z*(starRingEnd ℂ (z i))‖)*‖Q‖ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.norm_mul]
    congr 1
    change
      (∏ j ∈ s.erase i, z j)*Q -
        (Z*Q)*(starRingEnd ℂ (z i)) =
      ((∏ j ∈ s.erase i, z j) -
        Z*(starRingEnd ℂ (z i)))*Q
    ring
  have hqEq :
      (∑ i ∈ s,
        ‖joinedProd s z q * q i -
          joinedProd s z q / (starRingEnd ℂ (q i))‖)
      =
      ‖Z‖*(∑ i ∈ s,
        ‖Q*q i-Q/(starRingEnd ℂ (q i))‖) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.norm_mul]
    congr 1
    change (Z*Q)*q i-(Z*Q)/(starRingEnd ℂ (q i)) =
      Z*(Q*q i-Q/(starRingEnd ℂ (q i)))
    simp only [div_eq_mul_inv]
    ring
  have hZ :
      (∑ i ∈ s,
        ‖(∏ j ∈ s.erase i, z j) -
          Z*(starRingEnd ℂ (z i))‖)
        ≤ 1-‖Z‖^2 :=
    complex_product_defect_le s z hz
  have hQ :
      (∑ i ∈ s,
        ‖Q*q i-Q/(starRingEnd ℂ (q i))‖)
        ≤ 1-‖Q‖^2 :=
    reciprocal_product_defect_le s q hq hq0
  rw [hzEq, hqEq]
  unfold joinedProd
  rw [Complex.norm_mul]
  exact
    (add_le_add
      (mul_le_mul_of_nonneg_right hZ (norm_nonneg Q))
      (mul_le_mul_of_nonneg_left hQ (norm_nonneg Z))).trans
    (two_unit_defects ‖Z‖ ‖Q‖ hZN
      (norm_nonneg Q) hQN)

/-! ## The centroid error decomposition -/

theorem centroid_error_decomposition
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m a : ℝ)
    (z q : ι → ℂ) (u : ℂ)
    (hm : 0 < m)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hq0 : ∀ i ∈ s, q i ≠ 0)
    (hsum : (∑ i ∈ s, q i) = (m:ℂ)*u)
    (hcent :
      (∑ i ∈ s, (1:ℂ)/(starRingEnd ℂ (q i))) +
      ((m:ℂ)/((m:ℂ)+1)) *
        (∑ i ∈ s, starRingEnd ℂ (z i)) =
      (a:ℂ)*(m:ℂ)^2/((m:ℂ)+1)) :
    ∃ E : ℂ,
      (∑ i ∈ s, rootCofactor s z q i) =
        ((a:ℂ)*(m:ℂ)-((m:ℂ)+1)*u) *
          joinedProd s z q + E ∧
      ‖E‖ ≤ (m+1)/m*(1-‖joinedProd s z q‖^2) := by
  let J : ℂ := joinedProd s z q
  let S : ℂ := ∑ i ∈ s, rootCofactor s z q i
  let c : ℝ := m/(m+1)
  let b : ℂ := (a:ℂ)*(m:ℂ)^2/((m:ℂ)+1)
  let dz : ι → ℂ := fun i =>
    rootCofactor s z q i-J*(starRingEnd ℂ (z i))
  let dq : ι → ℂ := fun i =>
    J*q i-J/(starRingEnd ℂ (q i))
  let T : ℂ :=
    (c:ℂ)*(∑ i ∈ s, dz i)+(∑ i ∈ s, dq i)
  let E : ℂ :=
    S-((a:ℂ)*(m:ℂ)-((m:ℂ)+1)*u)*J
  have hnR : 0 < m+1 := by linarith only [hm]
  have hc0 : 0 ≤ c := by
    dsimp only [c]
    exact div_nonneg hm.le hnR.le
  have hc1 : c ≤ 1 := by
    dsimp only [c]
    apply (div_le_iff₀ hnR).2
    linarith
  have hcC : (c:ℂ) = (m:ℂ)/((m:ℂ)+1) := by
    dsimp only [c]
    push_cast <;> rfl
  have hb :
      (∑ i ∈ s, (1:ℂ)/(starRingEnd ℂ (q i))) +
        (c:ℂ)*(∑ i ∈ s, starRingEnd ℂ (z i)) =
      b := by
    rw [hcC]
    exact hcent
  have hdz :
      (∑ i ∈ s, dz i) =
        S-J*(∑ i ∈ s, starRingEnd ℂ (z i)) := by
    dsimp only [dz, S]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hdq :
      (∑ i ∈ s, dq i) =
        J*(∑ i ∈ s, q i) -
        J*(∑ i ∈ s, (1:ℂ)/(starRingEnd ℂ (q i))) := by
    simp only [dq, Finset.sum_sub_distrib,
      Finset.mul_sum, div_eq_mul_inv, one_mul]
  have hT_formula :
      T = (c:ℂ)*S+J*((m:ℂ)*u)-b*J := by
    dsimp only [T]
    rw [hdz, hdq, hsum, ← hb]
    ring
  have hT : ‖T‖ ≤ 1-‖J‖^2 := by
    have hz0 : 0 ≤ ∑ i ∈ s, ‖dz i‖ :=
      Finset.sum_nonneg (fun i _ => norm_nonneg (dz i))
    have hcz :
        c*(∑ i ∈ s, ‖dz i‖) ≤ ∑ i ∈ s, ‖dz i‖ := calc
      _ ≤ 1*(∑ i ∈ s, ‖dz i‖) :=
        mul_le_mul_of_nonneg_right hc1 hz0
      _ = _ := one_mul _
    calc
      ‖T‖ ≤
          ‖(c:ℂ)*(∑ i ∈ s, dz i)‖ +
          ‖∑ i ∈ s, dq i‖ := norm_add_le _ _
      _ = c*‖∑ i ∈ s, dz i‖ +
          ‖∑ i ∈ s, dq i‖ := by
        rw [Complex.norm_mul, Complex.norm_of_nonneg hc0]
      _ ≤ c*(∑ i ∈ s, ‖dz i‖) +
          (∑ i ∈ s, ‖dq i‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (norm_sum_le s dz) hc0)
          (norm_sum_le s dq)
      _ ≤ (∑ i ∈ s, ‖dz i‖) +
          (∑ i ∈ s, ‖dq i‖) :=
        add_le_add hcz (le_refl _)
      _ ≤ _ := joined_product_defect_le s z q hz hq hq0
  have hnC : (m:ℂ)+1 ≠ 0 := by
    intro h
    have hr : m+1 = 0 := by
      simpa using congrArg Complex.re h
    linarith only [hm, hr]
  have hEeq : (c:ℂ)*E = T := by
    rw [hT_formula, hcC]
    dsimp only [E, b]
    field_simp [hnC] <;> ring
  rw [← hEeq, Complex.norm_mul,
    Complex.norm_of_nonneg hc0] at hT
  have hratio : 0 ≤ (m+1)/m := by positivity
  have hscale :=
    mul_le_mul_of_nonneg_left hT hratio
  have hprod : ((m+1)/m)*c = 1 := by
    dsimp only [c]
    field_simp [ne_of_gt hm, ne_of_gt hnR] <;> ring
  rw [← mul_assoc, hprod, one_mul] at hscale
  refine ⟨E, ?_, ?_⟩
  · change S =
      ((a:ℂ)*(m:ℂ)-((m:ℂ)+1)*u)*J+E
    dsimp only [E]
    ring
  · exact hscale

/-! ## The quantitative origin estimate -/

private theorem norm_sq_components (v : ℂ) :
    ‖v‖^2 = v.re^2+v.im^2 := by
  rw [Complex.sq_norm]
  change v.re*v.re+v.im*v.im =
    v.re^2+v.im^2
  ring

theorem origin_vector_bound
    (m a : ℝ) (u J E : ℂ)
    (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hu : ‖u‖ ≤ 1)
    (hJ : ‖J‖ ≤ 1)
    (hE : ‖E‖ ≤ (m+1)/m*(1-‖J‖^2)) :
    ‖J*((1:ℂ)+(m:ℂ)*(a:ℂ)^2-(a:ℂ)*u)+(a:ℂ)*E‖
      ≤ 1+m*a^2-a*u.re+(1-u.re^2)/(2*m) := by
  let v : ℂ :=
    (1:ℂ)+(m:ℂ)*(a:ℂ)^2-(a:ℂ)*u
  let d : ℝ := 1+m*a^2-a*u.re
  let e : ℝ := (1-u.re^2)/(2*m)
  let r : ℝ := ‖J‖
  let k : ℝ := a*((m+1)/m)
  have hm0 : 0 < m := by linarith only [hm]
  have hk0 : 0 ≤ k := by
    dsimp only [k]
    positivity
  have hr1 : r ≤ 1 := hJ
  have hx : u.re ≤ 1 :=
    (Complex.re_le_norm u).trans hu
  have hu2 : u.re^2+u.im^2 ≤ 1 := by
    have hp := mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 1+‖u‖ by positivity)
    nlinarith only [hp, norm_sq_components u]
  have hAx : 0 ≤ a*(1-u.re) :=
    mul_nonneg ha0.le (sub_nonneg.mpr hx)
  have hdge : m*a^2 ≤ d := by
    dsimp only [d]
    nlinarith only [ha1, hAx]
  have hd0 : 0 < d :=
    lt_of_lt_of_le (by positivity) hdge
  have he0 : 0 ≤ e := by
    dsimp only [e]
    apply div_nonneg
    · nlinarith only [hu2, sq_nonneg u.im]
    · positivity
  have hvre : v.re = d := by
    simp [v, d, pow_two, Complex.add_re,
      Complex.sub_re, Complex.mul_re,
      Complex.mul_im] <;> ring
  have hvim : v.im = -a*u.im := by
    simp [v, pow_two, Complex.add_im,
      Complex.sub_im, Complex.mul_re,
      Complex.mul_im] <;> ring
  have hvsq : ‖v‖^2 = d^2+a^2*u.im^2 := by
    rw [norm_sq_components v, hvre, hvim]
    ring
  have heq : 2*m*e = 1-u.re^2 := by
    dsimp only [e]
    field_simp [ne_of_gt hm0] <;> ring
  have heq' : 2*(m*a^2)*e = a^2*(1-u.re^2) := calc
    _ = a^2*(2*m*e) := by ring
    _ = _ := by rw [heq]
  have hp := mul_nonneg (sub_nonneg.mpr hdge) he0
  have hy : u.im^2 ≤ 1-u.re^2 := by
    nlinarith only [hu2]
  have hpy := mul_le_mul_of_nonneg_left hy (sq_nonneg a)
  have hsq : ‖v‖^2 ≤ (d+e)^2 := by
    nlinarith only [hvsq, heq', hp, hpy, sq_nonneg e]
  have hvupper : ‖v‖ ≤ d+e := by
    by_contra! h
    have hp' :
        0 < (‖v‖-(d+e))*(‖v‖+(d+e)) :=
      mul_pos (sub_pos.mpr h)
        (by linarith only [norm_nonneg v, hd0, he0])
    nlinarith only [hp', hsq]

  -- The lower estimate needed to absorb the product defect.
  have hbase :
      2*a*(m+1) ≤ m*(1+m*a^2-a) := by
    have h1 : 0 ≤ m-4 := by linarith only [hm]
    have h2 : 0 ≤ (m-2)*a :=
      mul_nonneg (by linarith only [hm]) ha0.le
    nlinarith only [sq_nonneg (m*a-2), h1, h2]
  have hk_eq : m*(2*k) = 2*a*(m+1) := by
    dsimp only [k]
    field_simp [ne_of_gt hm0] <;> ring
  have h2k : 2*k ≤ 1+m*a^2-a := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hm0
    nlinarith only [hh, hbase, hk_eq]
  have hdlo : 1+m*a^2-a ≤ d := by
    dsimp only [d]
    nlinarith only [hAx]
  have hvlo := Complex.re_le_norm v
  rw [hvre] at hvlo
  have hC : 2*k ≤ ‖v‖ :=
    h2k.trans (hdlo.trans hvlo)
  have hkr : k*(1+r) ≤ ‖v‖ := calc
    _ ≤ k*2 :=
      mul_le_mul_of_nonneg_left
        (by linarith only [hr1]) hk0
    _ = 2*k := by ring
    _ ≤ _ := hC
  have hr_bound : r*‖v‖+k*(1-r^2) ≤ ‖v‖ := by
    have hh :=
      mul_nonneg (sub_nonneg.mpr hr1)
        (sub_nonneg.mpr hkr)
    nlinarith only [hh]
  have hEa : a*‖E‖ ≤ k*(1-r^2) := by
    simpa only [k, r, mul_assoc] using
      mul_le_mul_of_nonneg_left hE ha0.le
  change ‖J*v+(a:ℂ)*E‖ ≤ d+e
  calc
    _ ≤ ‖J*v‖+‖(a:ℂ)*E‖ := norm_add_le _ _
    _ = r*‖v‖+a*‖E‖ := by
      rw [Complex.norm_mul, Complex.norm_mul,
        Complex.norm_of_nonneg ha0.le]
    _ ≤ r*‖v‖+k*(1-r^2) :=
      add_le_add (le_refl _) hEa
    _ ≤ ‖v‖ := hr_bound
    _ ≤ _ := hvupper

/-! ## Combination with the two origin identities -/

theorem origin_linear_bound_from_identities
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m a : ℝ)
    (z q : ι → ℂ) (u τ I F1 : ℂ)
    (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hq0 : ∀ i ∈ s, q i ≠ 0)
    (hu : ‖u‖ ≤ 1)
    (hτ : ‖τ‖ = 1)
    (hsum : (∑ i ∈ s, q i) = (m:ℂ)*u)
    (hcent :
      (∑ i ∈ s, (1:ℂ)/(starRingEnd ℂ (q i))) +
      ((m:ℂ)/((m:ℂ)+1)) *
        (∑ i ∈ s, starRingEnd ℂ (z i)) =
      (a:ℂ)*(m:ℂ)^2/((m:ℂ)+1))
    (hI :
      I = (τ/((m:ℂ)+1))*joinedProd s z q)
    (hF :
      F1 = (τ/((m:ℂ)+1)) *
        (joinedProd s z q +
          (a:ℂ)*(∑ i ∈ s, rootCofactor s z q i))) :
    ‖F1+(a:ℂ)*(m:ℂ)*u*I‖ ≤
      (1+m*a^2-a*u.re+(1-u.re^2)/(2*m))/(m+1) := by
  have hm0 : 0 < m := by linarith only [hm]
  obtain ⟨E, hS, hE⟩ :=
    centroid_error_decomposition s m a z q u
      hm0 hz hq hq0 hsum hcent
  have hV := origin_vector_bound m a u
    (joinedProd s z q) E hm ha0 ha1 hu
    (joined_prod_norm_le_one s z q hz hq) hE
  have hcomb :
      F1+(a:ℂ)*(m:ℂ)*u*I =
        (τ/((m:ℂ)+1)) *
        (joinedProd s z q *
          ((1:ℂ)+(m:ℂ)*(a:ℂ)^2-(a:ℂ)*u) +
          (a:ℂ)*E) := by
    rw [hF, hI, hS]
    ring
  have hn_norm : ‖(m:ℂ)+1‖ = m+1 := by
    calc
      _ = ‖((m+1:ℝ):ℂ)‖ := by
        congr 1 <;> push_cast <;> rfl
      _ = _ := Complex.norm_of_nonneg
        (by linarith only [hm])
  rw [hcomb, Complex.norm_mul, Complex.norm_div,
    hτ, hn_norm]
  calc
    _ ≤ (1/(m+1)) *
        (1+m*a^2-a*u.re+(1-u.re^2)/(2*m)) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    _ = _ := by ring

end SendovProof

#print axioms SendovProof.joined_product_defect_le
#print axioms SendovProof.centroid_error_decomposition
#print axioms SendovProof.origin_vector_bound
#print axioms SendovProof.origin_linear_bound_from_identities
