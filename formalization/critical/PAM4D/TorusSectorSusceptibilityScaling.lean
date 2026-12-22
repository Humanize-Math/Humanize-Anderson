import PAM4D.TorusSectorWardExpectation
import PAM4D.TorusSectorBare

/-! Homogeneous scaling of the actual finite slit-sector Ward polynomial. -/

open Filter Function Finset MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => PhysicalTorusOperator L

theorem torusSectorNormalizedParametrix_rescaleCoupling
    (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ n : ℕ, Integrable (fun ω => (1+‖A ω‖)^n) P)
    (g v : ℝ) (m : ℂ) (N : ℕ) (ω : Ω) :
    let b (g : ℝ) (q : ℕ) (z : ℂ) := (torusSectorBarePolynomial A hAM hMom N g z).coeff (2*q)
    let F (g : ℝ) := torusSectorMassParametrix (N+1) (torusMultiplication ((g:ℂ) • A ω))
      ((range (N/2+1)).erase 0) (b g) m
    F (v*g) = rescaleCoupling v (F g) := by
  intro b F
  let U (g : ℝ) := torusPotentialPolynomial (torusMultiplication ((g:ℂ) • A ω))
    ((range (N/2+1)).erase 0) (fun q => algebraMap ℂ Op (b g q m))
  have hU : U (v*g) = rescaleCoupling v (U g) := by
    unfold U torusPotentialPolynomial
    simp only [map_sub,map_sum,rescaleCoupling_monomial,pow_one]
    congr 1
    · congr 1
      simp only [← torusMultiplicationCLM_apply,Complex.ofReal_mul,mul_smul,map_smul]
      rfl
    · apply sum_congr rfl
      intro q hq
      have hqN : 2*q ≤ N := by have := mem_range.mp (mem_erase.mp hq).2; omega
      have hqB := stochasticNormalizedBarePolynomial_rescale_coeff A hAM hMom (0 : T) N
        (torusContinuousSectorResolvent m) g v hqN
      change b (v*g) q m = v^(2*q) • b g q m at hqB
      rw [hqB]
      congr 1
      simp only [Algebra.algebraMap_eq_smul_one,smul_assoc]
  change torusParametrixPolynomial (N+1) (torusSectorMassResolvent m) (U (v*g)) =
    rescaleCoupling v (torusParametrixPolynomial (N+1) (torusSectorMassResolvent m) (U g))
  rw [hU]
  simp only [torusParametrixPolynomial,map_mul,map_add,map_one,rescaleCoupling_C,map_finiteVertex]

theorem torusSectorNormalizedSusceptibility_coeff_rescaleCoupling
    (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ n : ℕ, Integrable (fun ω => (1+‖A ω‖)^n) P)
    (g v : ℝ) (m : ℂ) (N : ℕ) {j : ℕ} (hj : j ≤ N+1) :
    let b (g : ℝ) (q : ℕ) (z : ℂ) := (torusSectorBarePolynomial A hAM hMom N g z).coeff (2*q)
    let F (g : ℝ) (ω : Ω) := torusSectorMassParametrix (N+1) (torusMultiplication ((g:ℂ) • A ω))
      ((range (N/2+1)).erase 0) (b g) m
    (torusSusceptibilityPolynomial P (N+1) (F (v*g)) m).coeff j =
      v^j • (torusSusceptibilityPolynomial P (N+1) (F g) m).coeff j := by
  intro b F
  rw [torusSusceptibilityPolynomial_coeff _ _ hj,torusSusceptibilityPolynomial_coeff _ _ hj]
  have h (ω : Ω) : F (v*g) ω = rescaleCoupling v (F g ω) :=
    torusSectorNormalizedParametrix_rescaleCoupling A hAM hMom g v m N ω
  simp only [h,← map_pow,rescaleCoupling_coeff,← torusOperatorKernelCoeffCLM_apply]
  have hlin (J : Op) : torusOperatorKernelCoeffCLM 0 0 (v^j • J) =
      (v^j : ℝ) • torusOperatorKernelCoeffCLM 0 0 J :=
    ((torusOperatorKernelCoeffCLM (L := L) 0 0).restrictScalars ℝ).map_smul (v^j) J
  simp only [hlin,integral_smul,Complex.real_smul]
  rw [integral_const_mul]
  ring

end PAM4D
