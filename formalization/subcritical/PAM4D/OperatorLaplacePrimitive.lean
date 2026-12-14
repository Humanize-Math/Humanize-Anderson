import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.NormedSpace.OperatorNorm.Mul

/-! Laplace transform of an interval primitive by the exact causal
Bochner convolution formula. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Interval

noncomputable section

namespace PAM4D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem causalBochnerLaplace_primitive (m : ℂ) (hm : 0 < m.re) (F : ℝ → E)
    (hF : IntegrableOn (fun s : ℝ => Complex.exp (-m * s) • F s) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => Complex.exp (-m * t) • (∫ s in (0)..t, F s)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, Complex.exp (-m * t) • (∫ s in (0)..t, F s)) =
        m⁻¹ • ∫ t : ℝ in Ioi 0, Complex.exp (-m * t) • F t := by
  let X (s : ℝ) := Complex.exp (-m * s) • F s
  let Y (s : ℝ) := Complex.exp (-m * s)
  let L : E →L[ℝ] ℂ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E).flip
  have hXI : IntegrableOn X (Ioi 0) := hF
  have hYI : IntegrableOn Y (Ioi 0) := integrableOn_exp_mul_complex_Ioi (by simpa using hm) 0
  have hConv := integrable_posConvolution (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) hXI hYI L
  have hEq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      Complex.exp (-m*t) • (∫ s in (0)..t, F s) = posConvolution X Y L volume t := by
    rw [posConvolution, indicator_of_mem ht, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s _
    change Complex.exp (-m*t) • F s = Y (t-s) • X s
    have hPhase : Complex.exp (-m*t) = Y (t-s) * Complex.exp (-m*s) := by
      simp only [Y, ← Complex.exp_add]
      apply congrArg Complex.exp
      push_cast
      ring
    rw [hPhase, mul_smul]
  have hYa : (∫ s in Ioi (0 : ℝ), Y s) = m⁻¹ := by
    change (∫ s : ℝ in Ioi 0, Complex.exp (-m*s)) = _
    rw [integral_exp_mul_complex_Ioi (by simpa using hm) 0]
    simp
  refine ⟨hConv.integrableOn.congr_fun (fun t ht => (hEq t ht).symm) measurableSet_Ioi, ?_⟩
  calc
    _ = ∫ t : ℝ in Ioi 0, posConvolution X Y L volume t := setIntegral_congr_fun measurableSet_Ioi hEq
    _ = ∫ t : ℝ in Ioi 0, ∫ s : ℝ in (0)..t, L (X s) (Y (t-s)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ ht => indicator_of_mem ht _)
    _ = L (∫ s in Ioi (0 : ℝ), X s) (∫ s in Ioi (0 : ℝ), Y s) :=
      integral_posConvolution (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) hXI hYI L
    _ = _ := by rw [hYa]; rfl

end PAM4D
