import SendovProof.PolynomialIdentities

/-!
# The strict Sendov bound for an interior zero

We remove the explicit factorization and real-root hypotheses of
`strict_sendov_factorized_real`. The factorizations below are indexed by
`Fin n`, so repetitions of roots and critical points are permitted.

The main theorem is `SendovProof.strict_sendov_interior`.
-/

open Polynomial
open scoped BigOperators

noncomputable section

namespace SendovProof

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## Factorization with the leading coefficient retained -/

private theorem complex_root_quotient
    (P : Polynomial ℂ) (a : ℂ)
    (hP : P ≠ 0) (ha : P.eval a = 0) :
    ∃ Q : Polynomial ℂ,
      P = (X - C a)*Q ∧
      Q.leadingCoeff = P.leadingCoeff ∧
      Q.natDegree+1 = P.natDegree := by
  have har : P.IsRoot a := ha
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr har
  have hQ0 : Q ≠ 0 := by
    intro h
    apply hP
    rw [hQ, h, mul_zero]
  have hX : (X-C a : Polynomial ℂ).Monic :=
    Polynomial.monic_X_sub_C a
  have hXlc : (X-C a : Polynomial ℂ).leadingCoeff = 1 := hX
  have hQlc : Q.leadingCoeff = P.leadingCoeff := by
    calc
      Q.leadingCoeff = ((X-C a)*Q).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul, hXlc, one_mul]
      _ = P.leadingCoeff :=
        congrArg (fun R : Polynomial ℂ => R.leadingCoeff) hQ.symm
  have hdeg : P.natDegree = 1+Q.natDegree := by
    rw [hQ, Polynomial.natDegree_mul hX.ne_zero hQ0,
      Polynomial.natDegree_X_sub_C]
  exact ⟨Q, hQ, hQlc, by omega⟩

/-- Factorization of a complex polynomial, indexed with multiplicity. -/
theorem complex_factorization_fin
    (n : ℕ) (P : Polynomial ℂ)
    (hn : P.natDegree = n) :
    ∃ z : Fin n → ℂ,
      P = C P.leadingCoeff * rootPolynomial Finset.univ z := by
  induction n generalizing P with
  | zero =>
    have hcoef : P.coeff 0 = P.leadingCoeff := by
      rw [← hn, Polynomial.coeff_natDegree]
    have hc : P = C P.leadingCoeff := by
      calc
        P = C (P.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hn
        _ = C P.leadingCoeff := by rw [hcoef]
    refine ⟨fun _ => 0, ?_⟩
    simpa only [rootPolynomial, Fin.prod_univ_zero, mul_one] using hc
  | succ n ih =>
    have hP0 : P ≠ 0 := by
      intro h
      simp [h] at hn <;> omega
    have hpdeg : P.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hP0, hn]
      intro h
      change ((n+1:ℕ):WithBot ℕ) = ((0:ℕ):WithBot ℕ) at h
      have hh : n+1 = 0 := WithBot.coe_inj.mp h
      omega
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root P hpdeg
    obtain ⟨Q, hPQ, hQlc, hQdeg⟩ :=
      complex_root_quotient P b hP0 hb
    have hQn : Q.natDegree = n := by omega
    obtain ⟨z, hz⟩ := ih Q hQn
    have hcons :
        rootPolynomial (Finset.univ : Finset (Fin (n+1))) (Fin.cons b z) =
          (X-C b) * rootPolynomial (Finset.univ : Finset (Fin n)) z := by
      simp only [rootPolynomial, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
    refine ⟨Fin.cons b z, ?_⟩
    calc
      P = (X-C b)*Q := hPQ
      _ = (X-C b)*(C Q.leadingCoeff * rootPolynomial Finset.univ z) :=
        congrArg (fun R : Polynomial ℂ => (X-C b)*R) hz
      _ = C P.leadingCoeff * ((X-C b)*rootPolynomial Finset.univ z) := by
        rw [hQlc] <;> ring
      _ = C P.leadingCoeff * rootPolynomial Finset.univ (Fin.cons b z) := by
        rw [hcons]

private theorem indexed_root_eval_zero
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) (i : ι) (hi : i ∈ s) :
    (rootPolynomial s z).eval (z i) = 0 := by
  rw [rootPolynomial_eval,
    ← Finset.mul_prod_erase s (fun j => z i-z j) hi,
    sub_self, zero_mul]

/-! ## Derivative degree and leading coefficient

These facts are proved directly from the coefficient formula to avoid
depending on derivative-degree lemmas introduced in later Mathlib versions.
-/

theorem complex_derivative_degree_and_leadingCoeff
    (P : Polynomial ℂ) (m : ℕ)
    (hP : P ≠ 0) (hn : P.natDegree = m+1) :
    P.derivative.natDegree = m ∧
      P.derivative.leadingCoeff = P.leadingCoeff*((m:ℂ)+1) := by
  have htop : P.derivative.coeff m = P.leadingCoeff*((m:ℂ)+1) := by
    rw [Polynomial.coeff_derivative, ← hn, Polynomial.coeff_natDegree]
  have hmC : ((m:ℂ)+1) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact_mod_cast (Nat.succ_ne_zero m)
  have htop0 : P.derivative.coeff m ≠ 0 := by
    rw [htop]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) hmC
  have hD0 : P.derivative ≠ 0 := by
    intro h
    apply htop0
    simp [h]
  have hupper : P.derivative.natDegree ≤ m := by
    by_contra hbad
    have hlt : P.natDegree < P.derivative.natDegree+1 := by omega
    have hv : P.coeff (P.derivative.natDegree+1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    have hDlc : P.derivative.leadingCoeff = 0 := by
      change P.derivative.coeff P.derivative.natDegree = 0
      rw [Polynomial.coeff_derivative, hv, zero_mul]
    exact (Polynomial.leadingCoeff_ne_zero.mpr hD0) hDlc
  have hDdeg : P.derivative.natDegree = m :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hupper htop0
  refine ⟨hDdeg, ?_⟩
  change P.derivative.coeff P.derivative.natDegree =
    P.leadingCoeff*((m:ℂ)+1)
  rw [hDdeg, htop]

/-! ## Removing the factorization hypothesis -/

private theorem strict_sendov_real_of_degree
    (m : ℕ) (P : Polynomial ℂ) (a : ℝ)
    (hm : 0 < m) (hdeg : P.natDegree = m+1)
    (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ha : P.eval (a:ℂ) = 0)
    (hroots : ∀ z : ℂ, P.eval z = 0 → ‖z‖ ≤ 1) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧ ‖w-(a:ℂ)‖ < 1 := by
  have hP0 : P ≠ 0 := by
    intro h
    simp [h] at hdeg <;> omega
  let s : Finset (Fin m) := Finset.univ
  have hs : s.card = m := by simp [s]
  have hs0 : 0 < s.card := by simpa only [hs] using hm

  -- Remove the distinguished root and enumerate the remaining roots.
  obtain ⟨Q, hPQ, hQlc, hQdeg⟩ :=
    complex_root_quotient P (a:ℂ) hP0 ha
  have hQm : Q.natDegree = m := by omega
  obtain ⟨z, hz⟩ := complex_factorization_fin m Q hQm
  have hQz : Q = C P.leadingCoeff * rootPolynomial s z := by
    simpa only [s, hQlc] using hz
  have hPf : P = C P.leadingCoeff * rootedPolynomial s (a:ℂ) z := by
    calc
      P = (X-C (a:ℂ))*Q := hPQ
      _ = (X-C (a:ℂ))*(C P.leadingCoeff * rootPolynomial s z) :=
        congrArg (fun R : Polynomial ℂ => (X-C (a:ℂ))*R) hQz
      _ = C P.leadingCoeff * rootedPolynomial s (a:ℂ) z := by
        unfold rootedPolynomial
        ring

  -- Enumerate all critical points, retaining their multiplicities.
  obtain ⟨hDdeg, hDlc'⟩ :=
    complex_derivative_degree_and_leadingCoeff P m hP0 hdeg
  obtain ⟨w, hw⟩ := complex_factorization_fin m P.derivative hDdeg
  have hN : rootDegreeC s = (m:ℂ)+1 := by
    rw [rootDegreeC, rootCountC_eq_natCast, hs]
  have hDlc : P.derivative.leadingCoeff = P.leadingCoeff * rootDegreeC s := by
    rw [hDlc', hN]
  have hw' : P.derivative =
      C (P.leadingCoeff * rootDegreeC s) * rootPolynomial s w := by
    simpa only [s, hDlc] using hw

  -- Cancel the nonzero leading coefficient. This is the monic reduction.
  have hDiff : P.derivative =
      C P.leadingCoeff * (rootedPolynomial s (a:ℂ) z).derivative := by
    have h := congrArg (fun R : Polynomial ℂ => R.derivative) hPf
    simpa only [Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add] using h
  have hc0 : (C P.leadingCoeff : Polynomial ℂ) ≠ 0 := by
    intro hc
    have h := congrArg (fun R : Polynomial ℂ => R.eval 0) hc
    have hL : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    exact hL (by simpa using h)
  have hd : DerivativeFactorization s (a:ℂ) z w := by
    change (rootedPolynomial s (a:ℂ) z).derivative =
      C (rootDegreeC s) * rootPolynomial s w
    apply mul_left_cancel₀ hc0
    calc
      C P.leadingCoeff * (rootedPolynomial s (a:ℂ) z).derivative =
          P.derivative := hDiff.symm
      _ = C (P.leadingCoeff * rootDegreeC s) * rootPolynomial s w := hw'
      _ = C P.leadingCoeff * (C (rootDegreeC s) * rootPolynomial s w) := by
        simp only [map_mul, mul_assoc]

  -- Every indexed root satisfies the original disk hypothesis.
  have hzB : ∀ i ∈ s, ‖z i‖ ≤ 1 := by
    intro i hi
    apply hroots (z i)
    have hz0 : (rootedPolynomial s (a:ℂ) z).eval (z i) = 0 := by
      simp only [rootedPolynomial, Polynomial.eval_mul,
        indexed_root_eval_zero s z i hi, mul_zero, zero_mul]
    have he := congrArg (fun R : Polynomial ℂ => R.eval (z i)) hPf
    simpa only [Polynomial.eval_mul, hz0, mul_zero] using he

  obtain ⟨i, hi, hclose⟩ :=
    strict_sendov_factorized_real s a z w hs0 ha0 ha1 hzB hd
  refine ⟨w i, ?_, hclose⟩
  have he := congrArg (fun R : Polynomial ℂ => R.eval (w i)) hw'
  simpa only [Polynomial.eval_mul, indexed_root_eval_zero s w i hi,
    mul_zero] using he

/-- Strict Sendov for a nonnegative real interior zero, without any
factorization hypotheses. -/
theorem strict_sendov_real
    (P : Polynomial ℂ) (a : ℝ)
    (hdeg : 2 ≤ P.natDegree)
    (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ha : P.eval (a:ℂ) = 0)
    (hroots : ∀ z : ℂ, P.eval z = 0 → ‖z‖ ≤ 1) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧ ‖w-(a:ℂ)‖ < 1 := by
  exact strict_sendov_real_of_degree (P.natDegree-1) P a
    (by omega) (by omega) ha0 ha1 ha hroots

/-! ## Rotation of the variable -/

def rotatedPolynomial (P : Polynomial ℂ) (u : ℂ) : Polynomial ℂ :=
  P.comp (C u * X)

theorem rotatedPolynomial_eval (P : Polynomial ℂ) (u z : ℂ) :
    (rotatedPolynomial P u).eval z = P.eval (u*z) := by
  simp [rotatedPolynomial, Polynomial.eval_comp]

theorem rotatedPolynomial_natDegree
    (P : Polynomial ℂ) (u : ℂ) (hu : u ≠ 0) :
    (rotatedPolynomial P u).natDegree = P.natDegree := by
  unfold rotatedPolynomial
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul hu,
    Polynomial.natDegree_X, mul_one]

theorem rotatedPolynomial_derivative_eval
    (P : Polynomial ℂ) (u z : ℂ) :
    (rotatedPolynomial P u).derivative.eval z =
      u * P.derivative.eval (u*z) := by
  simp [rotatedPolynomial, Polynomial.derivative_comp,
    Polynomial.derivative_mul, Polynomial.eval_comp, Polynomial.eval_mul] <;> ring

/-! ## Main theorem -/

/-- Every interior zero of a complex polynomial of degree at least two
whose zeros are all in the closed unit disk has a critical point at
distance strictly less than one. No simplicity or monicity hypothesis
is imposed. -/
theorem strict_sendov_interior
    (P : Polynomial ℂ) (a : ℂ)
    (hdeg : 2 ≤ P.natDegree)
    (ha : P.eval a = 0)
    (haD : ‖a‖ < 1)
    (hroots : ∀ z : ℂ, P.eval z = 0 → ‖z‖ ≤ 1) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧ ‖w-a‖ < 1 := by
  by_cases hzero : a = 0
  · subst a
    have h0 : P.eval ((0:ℝ):ℂ) = 0 := by simpa using ha
    simpa using strict_sendov_real P 0 hdeg
      (by norm_num) (by norm_num) h0 hroots
  · let r : ℝ := ‖a‖
    have hr0 : 0 < r := norm_pos_iff.mpr hzero
    have hr1 : r < 1 := haD
    let u : ℂ := a/(r:ℂ)
    have hrC : (r:ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hr0)
    have huN : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, Complex.norm_of_nonneg hr0.le]
      change r/r = 1
      exact div_self (ne_of_gt hr0)
    have hu0 : u ≠ 0 := by
      intro h
      simpa [h] using huN
    have huA : u*(r:ℂ) = a := by
      dsimp only [u]
      field_simp [hrC] <;> ring
    let Q : Polynomial ℂ := rotatedPolynomial P u
    have hQdeg : 2 ≤ Q.natDegree := by
      change 2 ≤ (rotatedPolynomial P u).natDegree
      rw [rotatedPolynomial_natDegree P u hu0]
      exact hdeg
    have hQa : Q.eval (r:ℂ) = 0 := by
      change (rotatedPolynomial P u).eval (r:ℂ) = 0
      rw [rotatedPolynomial_eval, huA]
      exact ha
    have hQr : ∀ z : ℂ, Q.eval z = 0 → ‖z‖ ≤ 1 := by
      intro z hz
      have hz' : P.eval (u*z) = 0 := by
        simpa only [Q, rotatedPolynomial_eval] using hz
      have hn := hroots (u*z) hz'
      rw [norm_mul, huN, one_mul] at hn
      exact hn
    obtain ⟨y, hy, hyclose⟩ :=
      strict_sendov_real Q r hQdeg hr0.le hr1 hQa hQr
    refine ⟨u*y, ?_, ?_⟩
    · have hy' : u * P.derivative.eval (u*y) = 0 := by
        simpa only [Q, rotatedPolynomial_derivative_eval] using hy
      rcases mul_eq_zero.mp hy' with h | h
      · exact (hu0 h).elim
      · exact h
    · have he : u*y-a = u*(y-(r:ℂ)) := by
        rw [mul_sub, huA]
      rw [he, norm_mul, huN, one_mul]
      exact hyclose

end SendovProof

#print axioms SendovProof.complex_factorization_fin
#print axioms SendovProof.complex_derivative_degree_and_leadingCoeff
#print axioms SendovProof.strict_sendov_real
#print axioms SendovProof.rotatedPolynomial_natDegree
#print axioms SendovProof.rotatedPolynomial_derivative_eval
#print axioms SendovProof.strict_sendov_interior
