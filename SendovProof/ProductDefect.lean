import SendovProof.PolarOrigin

/-!
# Finite product and complex product defect estimates

The elementary two-factor inequality is iterated over a finite set.
The complex forms include the omission of a possibly zero root and the
reciprocal form for a nonzero critical-point parameter.
-/

open scoped BigOperators

namespace SendovProof

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- A product of numbers in the closed unit interval is at most one.
This elementary proof avoids depending on changes to the Mathlib name
of the corresponding finite product inequality. -/
theorem product_le_one_of_bounds
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    (∀ i ∈ s, 0 ≤ v i) →
    (∀ i ∈ s, v i ≤ 1) →
    (∏ i ∈ s, v i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | @insert a s ha ih =>
    intro h0 h1
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have h0s : ∀ i ∈ s, 0 ≤ v i :=
      fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1s : ∀ i ∈ s, v i ≤ 1 :=
      fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha]
    calc
      v a * (∏ i ∈ s, v i) ≤ v a * 1 :=
        mul_le_mul_of_nonneg_left (ih h0s h1s) ha0
      _ ≤ 1 := by simpa using ha1

private theorem product_defect_two
    (s t : ℝ)
    (_hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - s^2)*t + s*(1 - t^2) ≤ 1 - (s*t)^2 := by
  have hst : s*t ≤ 1 := calc
    s*t ≤ 1*t := mul_le_mul_of_nonneg_right hs1 ht0
    _ ≤ 1 := by simpa using ht1
  have hp : 0 ≤ (1-s)*(1-t)*(1-s*t) :=
    mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hs1)
        (sub_nonneg.mpr ht1))
      (sub_nonneg.mpr hst)
  nlinarith only [hp]

theorem product_defect_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    (∀ i ∈ s, 0 ≤ v i) →
    (∀ i ∈ s, v i ≤ 1) →
    (∑ i ∈ s, (1-(v i)^2) *
      ∏ j ∈ s.erase i, v j)
      ≤ 1-(∏ i ∈ s, v i)^2 := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | @insert a s ha ih =>
    intro h0 h1
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have h0s : ∀ i ∈ s, 0 ≤ v i :=
      fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1s : ∀ i ∈ s, v i ≤ 1 :=
      fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hp0 : 0 ≤ ∏ i ∈ s, v i :=
      Finset.prod_nonneg h0s
    have hp1 : (∏ i ∈ s, v i) ≤ 1 :=
      product_le_one_of_bounds s v h0s h1s
    have he :
        (∑ i ∈ insert a s, (1-(v i)^2) *
          ∏ j ∈ (insert a s).erase i, v j) =
        (1-(v a)^2)*(∏ j ∈ s, v j) +
          v a*(∑ i ∈ s, (1-(v i)^2) *
            ∏ j ∈ s.erase i, v j) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha,
        Finset.mul_sum]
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
      ring
    rw [he, Finset.prod_insert ha]
    exact
      (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left
          (ih h0s h1s) ha0)).trans
        (product_defect_two (v a)
          (∏ i ∈ s, v i) ha0 ha1 hp0 hp1)

private theorem complex_omission_norm
    (z p : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p-z*p*(starRingEnd ℂ z)‖ =
      (1-‖z‖^2)*‖p‖ := by
  have hn : 0 ≤ 1-‖z‖^2 := by
    have ht := mul_nonneg (norm_nonneg z)
      (sub_nonneg.mpr hz)
    nlinarith only [hz, ht]
  calc
    _ = ‖p*(1-z*(starRingEnd ℂ z))‖ := by
      congr 1
      ring
    _ = ‖p*((1-‖z‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.mul_conj'] <;> push_cast <;> ring
    _ = _ := by
      rw [Complex.norm_mul, Complex.norm_of_nonneg hn,
        mul_comm]

theorem complex_product_defect_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℂ)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    (∑ i ∈ s,
      ‖(∏ j ∈ s.erase i, v j) -
        (∏ j ∈ s, v j)*(starRingEnd ℂ (v i))‖)
      ≤ 1-‖∏ i ∈ s, v i‖^2 := by
  calc
    _ = ∑ i ∈ s, (1-‖v i‖^2) *
        ∏ j ∈ s.erase i, ‖v j‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_prod_erase s v hi]
      rw [complex_omission_norm (v i)
        (∏ j ∈ s.erase i, v j) (hv i hi),
        Complex.norm_prod]
    _ ≤ 1-(∏ i ∈ s, ‖v i‖)^2 :=
      product_defect_le s (fun i => ‖v i‖)
        (fun i _ => norm_nonneg (v i)) hv
    _ = _ := by rw [Complex.norm_prod]

private theorem reciprocal_defect_norm
    (q p : ℂ) (hq : q ≠ 0) :
    ‖(q*p)*q-(q*p)/(starRingEnd ℂ q)‖ =
      ‖p-(q*p)*(starRingEnd ℂ q)‖ := by
  have hc : starRingEnd ℂ q ≠ 0 := by
    intro h
    apply hq
    apply norm_eq_zero.mp
    rw [← Complex.norm_conj q, h, norm_zero]
  have hn : ‖q‖ ≠ 0 :=
    fun h => hq (norm_eq_zero.mp h)
  have hu : ‖q/(starRingEnd ℂ q)‖ = 1 := by
    rw [Complex.norm_div, Complex.norm_conj, div_self hn]
  have he :
      (q*p)*q-(q*p)/(starRingEnd ℂ q) =
        (q/(starRingEnd ℂ q)) *
          ((q*p)*(starRingEnd ℂ q)-p) := by
    field_simp [hc] <;> ring
  rw [he, Complex.norm_mul, hu, one_mul, norm_sub_rev]

theorem reciprocal_product_defect_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℂ)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hv0 : ∀ i ∈ s, v i ≠ 0) :
    (∑ i ∈ s,
      ‖(∏ j ∈ s, v j)*v i -
        (∏ j ∈ s, v j)/(starRingEnd ℂ (v i))‖)
      ≤ 1-‖∏ i ∈ s, v i‖^2 := by
  calc
    _ = ∑ i ∈ s,
        ‖(∏ j ∈ s.erase i, v j) -
          (∏ j ∈ s, v j)*(starRingEnd ℂ (v i))‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_prod_erase s v hi]
      exact reciprocal_defect_norm (v i)
        (∏ j ∈ s.erase i, v j) (hv0 i hi)
    _ ≤ _ := complex_product_defect_le s v hv

end SendovProof

#print axioms SendovProof.product_le_one_of_bounds
#print axioms SendovProof.product_defect_le
#print axioms SendovProof.complex_product_defect_le
#print axioms SendovProof.reciprocal_product_defect_le
