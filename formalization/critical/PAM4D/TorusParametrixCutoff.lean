import PAM4D.TorusNormalizedWard

/-! Equality of the physical coefficients read from the shorter parametrix
and from the auxiliary, longer cumulant hierarchy. -/

open Filter Function Finset MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "Op" => PhysicalTorusOperator L

theorem torusPotentialPolynomial_coeff_agree (X : Op) {N N' j : ℕ} (hj : j ≤ N) (hN : N ≤ N')
    (B B' : ℕ → Op) (hB : ∀ q, 2*q ≤ N → B q = B' q) :
    (torusPotentialPolynomial X ((range (N/2+1)).erase 0) B).coeff j =
      (torusPotentialPolynomial X ((range (N'/2+1)).erase 0) B').coeff j := by
  let S := (range (N/2+1)).erase 0
  let S' := (range (N'/2+1)).erase 0
  have hS (q : ℕ) : q ∈ S ↔ 0 < q ∧ 2*q ≤ N := by
    simp only [S,mem_erase,mem_range]
    omega
  have hS' (q : ℕ) : q ∈ S' ↔ 0 < q ∧ 2*q ≤ N' := by
    simp only [S',mem_erase,mem_range]
    omega
  simp only [torusPotentialPolynomial, coeff_sub, finset_sum_coeff]
  apply congrArg ((monomial 1 X).coeff j - ·)
  change (∑ q ∈ S, (monomial (2*q) (B q)).coeff j) = ∑ q ∈ S', (monomial (2*q) (B' q)).coeff j
  have hSub : S ⊆ S' := fun q hq => (hS' q).mpr ⟨((hS q).mp hq).1,((hS q).mp hq).2.trans hN⟩
  calc
    _ = ∑ q ∈ S, (monomial (2*q) (B' q)).coeff j := by
      apply sum_congr rfl
      intro q hq
      rw [hB q ((hS q).mp hq).2]
    _ = _ := sum_subset hSub fun q hq hq' => coeff_monomial_of_ne _ (fun h =>
      hq' ((hS q).mpr ⟨((hS' q).mp hq).1,h.le.trans hj⟩))

theorem torusParametrixPolynomial_coeff_agree (G : Op) {U V : Op[X]} {N N' j : ℕ}
    (hU : VanishesBelow 1 U) (hV : VanishesBelow 1 V) (hj : j ≤ N) (hN : N ≤ N')
    (hUV : ∀ n ≤ N, U.coeff n = V.coeff n) :
    (torusParametrixPolynomial (N+1) G U).coeff j = (torusParametrixPolynomial (N'+1) G V).coeff j := by
  have hZero : VanishesBelow (N+1) (U-V) := by
    intro n hn
    rw [coeff_sub, hUV n (Nat.lt_succ_iff.mp hn), sub_self]
  have hVertex : (finiteVertex (N+1) U (C G)).coeff j = (finiteVertex (N+1) V (C G)).coeff j := by
    apply sub_eq_zero.mp
    rw [coeff_finiteVertex_sub_eq_coeff_sub hU hV hZero (hj.trans (Nat.le_succ N)), hZero _ (Nat.lt_succ_of_le hj)]
  simp only [torusParametrixPolynomial_eq,coeff_add,coeff_mul_C,coeff_C_mul]
  rw [hVertex,coeff_finiteVertex_cutoff hV hj hN]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
local notation "T" => PAMTorus L

/-- The same coefficient of the actual numerical resolvent can be computed
with the bare recursion stopped at the physical degree or at a larger degree. -/
theorem torusNormalizedParametrix_coeff_cutoff
    (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ n : ℕ, Integrable (fun ω => (1+‖A ω‖)^n) P)
    (g : ℝ) (m : ℂ) (hm : 0 < m.re) (ω : Ω) {N N' j : ℕ} (hj : j ≤ N) (hN : N ≤ N') :
    let b (M q : ℕ) (z : ℂ) := (torusNormalizedBareMassPolynomial A hAM hMom M g z).coeff (2*q)
    let F (M : ℕ) := torusMassParametrix (M+1) (torusMultiplication ((g:ℂ) • A ω))
      ((range (M/2+1)).erase 0) (b M) m
    (F N).coeff j = (F N').coeff j := by
  intro b F
  unfold F torusMassParametrix torusFreeMassResolvent
  rw [dif_pos hm]
  refine torusParametrixPolynomial_coeff_agree _ ?_ ?_ hj hN ?_
  · exact torusPotentialPolynomial_vanishesBelow _ _ _ fun q hq =>
      Nat.pos_of_ne_zero (Finset.mem_erase.mp hq).1
  · exact torusPotentialPolynomial_vanishesBelow _ _ _ fun q hq =>
      Nat.pos_of_ne_zero (Finset.mem_erase.mp hq).1
  · intro d hd
    apply torusPotentialPolynomial_coeff_agree _ hd hN
    intro q hq
    unfold b torusNormalizedBareMassPolynomial
    rw [stochasticNormalizedBarePolynomial_coeff_cutoff A hAM hMom (0 : T) (torusContinuousMassResolvent m) g hq hN]

/-- Squaring the finite parametrix preserves equality through a common
retained degree, including after the actual expected zero-mode test. -/
theorem torusNormalizedSusceptibility_coeff_cutoff
    (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ n : ℕ, Integrable (fun ω => (1+‖A ω‖)^n) P)
    (g : ℝ) (m : ℂ) (hm : 0 < m.re) {N N' j : ℕ} (hj : j ≤ N) (hN : N ≤ N') :
    let b (M q : ℕ) (z : ℂ) := (torusNormalizedBareMassPolynomial A hAM hMom M g z).coeff (2*q)
    let F (M : ℕ) (ω : Ω) := torusMassParametrix (M+1) (torusMultiplication ((g:ℂ) • A ω))
      ((range (M/2+1)).erase 0) (b M) m
    (torusSusceptibilityPolynomial P (N+1) (F N) m).coeff j =
      (torusSusceptibilityPolynomial P (N'+1) (F N') m).coeff j := by
  intro b F
  rw [torusSusceptibilityPolynomial_coeff _ _ (hj.trans (Nat.le_succ N)),
    torusSusceptibilityPolynomial_coeff _ _ (hj.trans (hN.trans (Nat.le_succ N')))]
  apply congrArg ((m^2) * ·)
  apply integral_congr_ae
  refine .of_forall fun ω => congrArg (fun U : Op => torusOperatorKernelCoeff U 0 0) ?_
  rw [pow_two,pow_two,coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro a ha
  have haEq := mem_antidiagonal.mp ha
  have h₁ : a.1 ≤ N := by omega
  have h₂ : a.2 ≤ N := by omega
  have h₁' : (F N ω).coeff a.1 = (F N' ω).coeff a.1 :=
    torusNormalizedParametrix_coeff_cutoff A hAM hMom g m hm ω h₁ hN
  have h₂' : (F N ω).coeff a.2 = (F N' ω).coeff a.2 :=
    torusNormalizedParametrix_coeff_cutoff A hAM hMom g m hm ω h₂ hN
  rw [h₁',h₂']

end PAM4D
