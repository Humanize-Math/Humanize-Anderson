import PAM4D.TorusParametrixCutoff
import PAM4D.TorusSectorWardExpectation
import PAM4D.TorusSectorBare

/-! Cutoff independence of the retained sector numerical coefficients. -/

open Filter Function Finset MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial
noncomputable section
namespace PAM4D
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => PhysicalTorusOperator L

theorem torusSectorNormalizedParametrix_coeff_cutoff
    (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ n : ℕ, Integrable (fun ω => (1+‖A ω‖)^n) P)
    (g : ℝ) (m : ℂ) (ω : Ω) {N N' j : ℕ} (hj : j ≤ N) (hN : N ≤ N') :
    let b (M q : ℕ) (z : ℂ) := (torusSectorBarePolynomial A hAM hMom M g z).coeff (2*q)
    let F (M : ℕ) := torusSectorMassParametrix (M+1) (torusMultiplication ((g:ℂ) • A ω))
      ((range (M/2+1)).erase 0) (b M) m
    (F N).coeff j = (F N').coeff j := by
  intro b F
  unfold F torusSectorMassParametrix
  refine torusParametrixPolynomial_coeff_agree _ ?_ ?_ hj hN ?_
  · exact torusPotentialPolynomial_vanishesBelow _ _ _ fun q hq =>
      Nat.pos_of_ne_zero (Finset.mem_erase.mp hq).1
  · exact torusPotentialPolynomial_vanishesBelow _ _ _ fun q hq =>
      Nat.pos_of_ne_zero (Finset.mem_erase.mp hq).1
  · intro d hd
    apply torusPotentialPolynomial_coeff_agree _ hd hN
    intro q hq
    unfold b torusSectorBarePolynomial
    rw [stochasticNormalizedBarePolynomial_coeff_cutoff A hAM hMom (0 : T) (torusContinuousSectorResolvent m) g hq hN]

/-- Squaring the finite parametrix preserves equality through a common
retained degree, including after the actual expected zero-mode test. -/
theorem torusSectorNormalizedSusceptibility_coeff_cutoff
    (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ n : ℕ, Integrable (fun ω => (1+‖A ω‖)^n) P)
    (g : ℝ) (m : ℂ) {N N' j : ℕ} (hj : j ≤ N) (hN : N ≤ N') :
    let b (M q : ℕ) (z : ℂ) := (torusSectorBarePolynomial A hAM hMom M g z).coeff (2*q)
    let F (M : ℕ) (ω : Ω) := torusSectorMassParametrix (M+1) (torusMultiplication ((g:ℂ) • A ω))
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
    torusSectorNormalizedParametrix_coeff_cutoff A hAM hMom g m ω h₁ hN
  have h₂' : (F N ω).coeff a.2 = (F N' ω).coeff a.2 :=
    torusSectorNormalizedParametrix_coeff_cutoff A hAM hMom g m ω h₂ hN
  rw [h₁',h₂']

end PAM4D
