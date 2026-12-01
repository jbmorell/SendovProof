import SendovProof.CentroidBounds

open scoped BigOperators

noncomputable section

namespace SendovProof

set_option autoImplicit false
set_option maxHeartbeats 3000000

/-! ## Finite arithmetic means -/

def finiteMean {ι : Type*}
    (s : Finset ι) (v : ι → ℝ) : ℝ :=
  (∑ i ∈ s, v i)/(s.card:ℝ)

theorem finiteMean_nonneg
    {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    0 ≤ finiteMean s v := by
  unfold finiteMean
  exact div_nonneg (Finset.sum_nonneg hv) (by positivity)

theorem finiteMean_mul_card
    {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hs : 0 < s.card) :
    (s.card:ℝ)*finiteMean s v = ∑ i ∈ s, v i := by
  have hsR : (0:ℝ) < (s.card:ℝ) := by
    exact_mod_cast hs
  unfold finiteMean
  field_simp [ne_of_gt hsR] <;> ring

/-! ## Elementary power inequality -/

private theorem power_tangent
    (k : ℕ) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((k:ℝ)+1)*x^k*y ≤
      y^(k+1)+(k:ℝ)*x^(k+1) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_right ih hy
    have h2 : 0 ≤ ((k:ℝ)+1)*x^k*(y-x)^2 :=
      mul_nonneg
        (mul_nonneg (by positivity) (pow_nonneg hx k))
        (sq_nonneg (y-x))
    simp only [Nat.cast_succ, pow_succ] at h1 ⊢
    nlinarith only [h1, h2]

private theorem mean_product_transition
    (k : ℕ) (a x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hmean : ((k:ℝ)+1)*y = (k:ℝ)*x+a) :
    a*x^k ≤ y^(k+1) := by
  have ht := power_tangent k x y hx hy
  have hm := congrArg (fun t : ℝ => x^k*t) hmean
  simp only [pow_succ] at ht ⊢
  nlinarith only [ht, hm]

private theorem mean_omission_transition
    (k : ℕ) (a x y : ℝ)
    (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hmean : ((k:ℝ)+1)*y = (k:ℝ)*x+a) :
    x^k+a*((k:ℝ)*x^(k-1)) ≤
      ((k:ℝ)+1)*y^k := by
  cases k with
  | zero =>
    omega
  | succ l =>
    have ht := power_tangent l x y hx hy
    have ht' := mul_le_mul_of_nonneg_left ht
      (show 0 ≤ ((l:ℝ)+2) by positivity)
    have hmul :=
      congrArg
        (fun t : ℝ => ((l:ℝ)+1)*x^l*t)
        hmean
    simp only [Nat.cast_succ, Nat.succ_sub_one,
      pow_succ] at hmul ht' ⊢
    nlinarith only [ht', hmul]

/-! ## Insertion formula for omitted products -/

theorem weighted_omitted_sum_insert
    {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (a : ι) (v w : ι → R)
    (ha : a ∉ s) :
    (∑ i ∈ insert a s, w i *
      ∏ j ∈ (insert a s).erase i, v j) =
    w a*(∏ j ∈ s, v j) +
      v a*(∑ i ∈ s, w i *
        ∏ j ∈ s.erase i, v j) := by
  rw [Finset.sum_insert ha,
    Finset.erase_insert ha, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hai : a ≠ i := by
    intro e
    apply ha
    simpa [e] using hi
  have han : a ∉ s.erase i :=
    fun h => ha (Finset.mem_erase.mp h).2
  rw [Finset.erase_insert_of_ne hai,
    Finset.prod_insert han]
  ac_rfl

/-! ## AM-GM and the required Maclaurin inequality -/

theorem product_and_omission_le_mean
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    (∀ i ∈ s, 0 ≤ v i) →
    (∏ i ∈ s, v i) ≤ (finiteMean s v)^s.card ∧
    (∑ i ∈ s, ∏ j ∈ s.erase i, v j) ≤
      (s.card:ℝ)*(finiteMean s v)^(s.card-1) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp [finiteMean]
  | @insert a s ha ih =>
    intro h0
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have h0s : ∀ i ∈ s, 0 ≤ v i :=
      fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    by_cases hs0 : s.card = 0
    · have hs : s = ∅ := Finset.card_eq_zero.mp hs0
      subst s
      simp [finiteMean]
    · let k : ℕ := s.card
      let x : ℝ := finiteMean s v
      let y : ℝ := finiteMean (insert a s) v
      have hk : 0 < k := Nat.pos_of_ne_zero hs0
      have hcard : (insert a s).card = k+1 := by
        simp [k, ha]
      have hx : 0 ≤ x := finiteMean_nonneg s v h0s
      have hy : 0 ≤ y :=
        finiteMean_nonneg (insert a s) v h0
      have hxs : (k:ℝ)*x = ∑ i ∈ s, v i :=
        finiteMean_mul_card s v hk
      have hys :
          ((k:ℝ)+1)*y = v a+∑ i ∈ s, v i := by
        have hY :=
          finiteMean_mul_card (insert a s) v
            (by rw [hcard]; omega)
        rw [hcard, Nat.cast_add, Nat.cast_one,
          Finset.sum_insert ha] at hY
        exact hY
      have hmean :
          ((k:ℝ)+1)*y = (k:ℝ)*x+v a := by
        rw [hys, hxs]
        ring
      have hbase := ih h0s
      have he :
          (∑ i ∈ insert a s,
            ∏ j ∈ (insert a s).erase i, v j) =
          (∏ j ∈ s, v j) +
            v a*(∑ i ∈ s, ∏ j ∈ s.erase i, v j) := by
        simpa using weighted_omitted_sum_insert s a v
          (fun _ => (1:ℝ)) ha
      constructor
      · rw [Finset.prod_insert ha, hcard]
        change v a*(∏ i ∈ s, v i) ≤ y^(k+1)
        exact
          (mul_le_mul_of_nonneg_left
            hbase.1 ha0).trans
          (mean_product_transition k (v a) x y
            hx hy hmean)
      · rw [he, hcard, Nat.cast_add, Nat.cast_one]
        try simp only [Nat.add_sub_cancel]
        change
          (∏ i ∈ s, v i) +
            v a*(∑ i ∈ s, ∏ j ∈ s.erase i, v j)
          ≤ ((k:ℝ)+1)*y^k
        calc
          _ ≤ x^k+v a*((k:ℝ)*x^(k-1)) :=
            add_le_add hbase.1
              (mul_le_mul_of_nonneg_left hbase.2 ha0)
          _ ≤ _ :=
            mean_omission_transition k (v a) x y
              hk hx hy hmean

/-! ## Quadratic mean inequality by the variance identity -/

theorem finiteMean_sq_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ)
    (hs : 0 < s.card) :
    (finiteMean s v)^2 ≤
      finiteMean s (fun i => (v i)^2) := by
  let x : ℝ := finiteMean s v
  have hmR : (0:ℝ) < (s.card:ℝ) := by
    exact_mod_cast hs
  have hsum : (s.card:ℝ)*x = ∑ i ∈ s, v i :=
    finiteMean_mul_card s v hs
  have hvar : 0 ≤ ∑ i ∈ s, (v i-x)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (v i-x))
  have he :
      (∑ i ∈ s, (v i-x)^2) =
      (∑ i ∈ s, (v i)^2) -
        (2*x)*(∑ i ∈ s, v i) +
        (s.card:ℝ)*x^2 := by
    calc
      _ = ∑ i ∈ s,
          ((v i)^2-(2*x)*v i+x^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,
          Finset.sum_sub_distrib,
          ← Finset.mul_sum s v (2*x),
          Finset.sum_const] <;>
          simp [nsmul_eq_mul] <;> ring
  rw [he, ← hsum] at hvar
  change x^2 ≤ (∑ i ∈ s, (v i)^2)/(s.card:ℝ)
  apply (le_div_iff₀ hmR).2
  nlinarith only [hvar]

private theorem mean_square_rpow_nat
    (v : ℝ) (k : ℕ) (hv : 0 ≤ v) :
    (v^2)^((k:ℝ)/2) = v^k := by
  calc
    _ = (v^(2:ℝ))^((k:ℝ)/2) := by
      rw [Real.rpow_two]
    _ = v^((2:ℝ)*((k:ℝ)/2)) :=
      (Real.rpow_mul hv _ _).symm
    _ = _ := by
      rw [show (2:ℝ)*((k:ℝ)/2) = (k:ℝ) by ring,
        Real.rpow_natCast]

theorem product_le_square_mean_rpow
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ)
    (hs : 0 < s.card)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∏ i ∈ s, v i) ≤
      (finiteMean s (fun i => (v i)^2))^
        ((s.card:ℝ)/2) := by
  let x : ℝ := finiteMean s v
  have hx : 0 ≤ x := finiteMean_nonneg s v hv
  calc
    _ ≤ x^s.card :=
      (product_and_omission_le_mean s v hv).1
    _ = (x^2)^((s.card:ℝ)/2) :=
      (mean_square_rpow_nat x s.card hx).symm
    _ ≤ _ :=
      Real.rpow_le_rpow
        (sq_nonneg x)
        (finiteMean_sq_le s v hs)
        (by positivity)

theorem omitted_products_le_square_mean
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ)
    (hs : 0 < s.card)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, ∏ j ∈ s.erase i, v j) ≤
      (s.card:ℝ) *
        (finiteMean s (fun i => (v i)^2))^
          (((s.card:ℝ)-1)/2) := by
  let x : ℝ := finiteMean s v
  have hx : 0 ≤ x := finiteMean_nonneg s v hv
  have hcard1 : (1:ℝ) ≤ (s.card:ℝ) := by
    exact_mod_cast (show 1 ≤ s.card by omega)
  have hcast :
      ((s.card-1:ℕ):ℝ) = (s.card:ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ s.card by omega),
      Nat.cast_one]
  calc
    _ ≤ (s.card:ℝ)*x^(s.card-1) :=
      (product_and_omission_le_mean s v hv).2
    _ = (s.card:ℝ)*(x^2)^(((s.card:ℝ)-1)/2) := by
      rw [← hcast, mean_square_rpow_nat x
        (s.card-1) hx]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow
          (sq_nonneg x)
          (finiteMean_sq_le s v hs)
          (by linarith only [hcard1]))
        (by positivity)

/-! ## Complex affine factors -/

private theorem mean_norm_sq_components (z : ℂ) :
    ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm]
  change z.re*z.re+z.im*z.im = z.re^2+z.im^2
  ring

private theorem affine_norm_squared
    (c d : ℝ) (z : ℂ) :
    ‖(c:ℂ)+(d:ℂ)*z‖^2 =
      c^2+2*c*d*z.re+d^2*‖z‖^2 := by
  rw [mean_norm_sq_components
    ((c:ℂ)+(d:ℂ)*z),
    mean_norm_sq_components z]
  simp [Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im] <;> ring

private theorem re_finset_sum
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι → ℂ) :
    (∑ i ∈ s, q i).re = ∑ i ∈ s, (q i).re := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Complex.add_re,
      ih, Finset.sum_insert ha]

theorem mean_q_norm_le_one
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι → ℂ) (u : ℂ)
    (hs : 0 < s.card)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) =
      ((s.card:ℝ):ℂ)*u) :
    ‖u‖ ≤ 1 := by
  have hmR : (0:ℝ) < (s.card:ℝ) := by
    exact_mod_cast hs
  have h := norm_sum_le s q
  rw [hsum, Complex.norm_mul,
    Complex.norm_of_nonneg hmR.le] at h
  have hS : (∑ i ∈ s, ‖q i‖) ≤ (s.card:ℝ) := calc
    _ ≤ ∑ i ∈ s, (1:ℝ) := Finset.sum_le_sum hq
    _ = _ := by simp
  have hh := h.trans hS
  by_contra! he
  have hp := mul_lt_mul_of_pos_left he hmR
  nlinarith only [hh, hp]

theorem affine_square_mean_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι → ℂ)
    (c d : ℝ) (u : ℂ)
    (hs : 0 < s.card)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) =
      ((s.card:ℝ):ℂ)*u) :
    finiteMean s
      (fun i => ‖(c:ℂ)+(d:ℂ)*q i‖^2)
      ≤ c^2+2*c*d*u.re+d^2 := by
  have hmR : (0:ℝ) < (s.card:ℝ) := by
    exact_mod_cast hs
  have hRe : (∑ i ∈ s, (q i).re) =
      (s.card:ℝ)*u.re := by
    rw [← re_finset_sum s q, hsum]
    simp [Complex.mul_re]
  have hpoint (i : ι) (hi : i ∈ s) :
      ‖(c:ℂ)+(d:ℂ)*q i‖^2 ≤
        c^2+2*c*d*(q i).re+d^2 := by
    have hq2 : ‖q i‖^2 ≤ 1 := by
      have hp :=
        mul_nonneg (sub_nonneg.mpr (hq i hi))
          (show 0 ≤ 1+‖q i‖ by positivity)
      nlinarith only [hp]
    rw [affine_norm_squared]
    have hh :=
      mul_le_mul_of_nonneg_left hq2 (sq_nonneg d)
    nlinarith only [hh]
  have hSum :
      (∑ i ∈ s, ‖(c:ℂ)+(d:ℂ)*q i‖^2) ≤
      (∑ i ∈ s, (c^2+2*c*d*(q i).re+d^2)) :=
    Finset.sum_le_sum hpoint
  have hEq :
      (∑ i ∈ s, (c^2+2*c*d*(q i).re+d^2)) =
        (s.card:ℝ)*(c^2+2*c*d*u.re+d^2) := by
    rw [Finset.sum_add_distrib,
      Finset.sum_add_distrib,
      ← Finset.mul_sum s
        (fun i => (q i).re) (2*c*d),
      Finset.sum_const, Finset.sum_const, hRe]
    simp [nsmul_eq_mul] <;> ring
  rw [hEq] at hSum
  unfold finiteMean
  apply (div_le_iff₀ hmR).2
  nlinarith only [hSum]

/-! ## The two finite bounds used in the polar-origin argument -/

theorem affine_product_norm_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι → ℂ)
    (c d : ℝ) (u : ℂ)
    (hs : 0 < s.card)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) =
      ((s.card:ℝ):ℂ)*u) :
    ‖∏ i ∈ s, ((c:ℂ)+(d:ℂ)*q i)‖ ≤
      (c^2+2*c*d*u.re+d^2)^((s.card:ℝ)/2) := by
  rw [Complex.norm_prod]
  have hp :=
    product_le_square_mean_rpow s
      (fun i => ‖(c:ℂ)+(d:ℂ)*q i‖) hs
      (fun i _ => norm_nonneg _)
  have hm :=
    affine_square_mean_le s q c d u hs hq hsum
  have h0 :
      0 ≤ finiteMean s
        (fun i => ‖(c:ℂ)+(d:ℂ)*q i‖^2) :=
    finiteMean_nonneg s _ (fun i _ => sq_nonneg _)
  exact hp.trans
    (Real.rpow_le_rpow h0 hm (by positivity))

theorem affine_omitted_products_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι → ℂ)
    (c d : ℝ) (u : ℂ)
    (hs : 0 < s.card)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) =
      ((s.card:ℝ):ℂ)*u) :
    (∑ i ∈ s,
      ∏ j ∈ s.erase i, ‖(c:ℂ)+(d:ℂ)*q j‖) ≤
      (s.card:ℝ) *
      (c^2+2*c*d*u.re+d^2)^(((s.card:ℝ)-1)/2) := by
  have hp :=
    omitted_products_le_square_mean s
      (fun i => ‖(c:ℂ)+(d:ℂ)*q i‖) hs
      (fun i _ => norm_nonneg _)
  have hm :=
    affine_square_mean_le s q c d u hs hq hsum
  have h0 :
      0 ≤ finiteMean s
        (fun i => ‖(c:ℂ)+(d:ℂ)*q i‖^2) :=
    finiteMean_nonneg s _ (fun i _ => sq_nonneg _)
  have hcard1 : (1:ℝ) ≤ (s.card:ℝ) := by
    exact_mod_cast (show 1 ≤ s.card by omega)
  exact hp.trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h0 hm
        (by linarith only [hcard1]))
      (by positivity))

end SendovProof

#print axioms SendovProof.product_and_omission_le_mean
#print axioms SendovProof.finiteMean_sq_le
#print axioms SendovProof.product_le_square_mean_rpow
#print axioms SendovProof.omitted_products_le_square_mean
#print axioms SendovProof.mean_q_norm_le_one
#print axioms SendovProof.affine_product_norm_le
#print axioms SendovProof.affine_omitted_products_le
