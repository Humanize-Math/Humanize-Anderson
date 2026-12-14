import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Laplace transform of an operator Duhamel equation, with the
one-sided Bochner convolution justified by integrability. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Interval

noncomputable section

namespace PAM4D

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R] [CompleteSpace R]
  [IsScalarTower ℝ ℂ R]

def operatorLaplace (m : ℂ) (F : ℝ → R) : R :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-m * (t : ℂ)) • F t

omit [NormedAlgebra ℝ R] [IsScalarTower ℝ ℂ R] in
theorem operatorLaplace_duhamel (m : ℂ) (V : R) (F G : ℝ → R)
    (hF : IntegrableOn (fun t : ℝ => Complex.exp (-m * (t : ℂ)) • F t) (Ioi 0))
    (hG : IntegrableOn (fun t : ℝ => Complex.exp (-m * (t : ℂ)) • G t) (Ioi 0))
    (hD : ∀ t : ℝ, 0 < t →
      F t = G t + ∫ s in Ioo (0 : ℝ) t, G (t-s) * (V * F s)) :
    operatorLaplace m F = operatorLaplace m G + operatorLaplace m G * V * operatorLaplace m F := by
  let F' (t : ℝ) := Complex.exp (-m * (t : ℂ)) • F t
  let G' (t : ℝ) := Complex.exp (-m * (t : ℂ)) • G t
  let H (t : ℝ) := G' t * V
  let mul := ContinuousLinearMap.mul ℝ R
  have hH : IntegrableOn H (Ioi 0) := (mul.flip V).integrable_comp hG
  have hC : IntegrableOn (posConvolution H F' mul) (Ioi (0 : ℝ)) :=
    (integrable_posConvolution (μ := volume) (ν := volume) hH hF mul).integrableOn
  have hEq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      F' t = G' t + posConvolution H F' mul volume t := by
    have ht₀ : 0 < t := ht
    conv_lhs =>
      dsimp only [F']
      rw [hD t ht₀, smul_add, ← integral_smul]
    rw [posConvolution, indicator_of_mem ht, intervalIntegral.integral_of_le ht₀.le,
      integral_Ioc_eq_integral_Ioo]
    have hSwap (Ψ : ℝ → R) :
        (∫ s in Ioo (0 : ℝ) t, Ψ (t - s)) = ∫ s in Ioo (0 : ℝ) t, Ψ s := by
      simp only [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₀.le]
      rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    let Ψ (s : ℝ) := mul (H s) (F' (t-s))
    have hPoint (s : ℝ) : Complex.exp (-m * (t : ℂ)) • (G (t-s) * (V * F s)) = Ψ (t-s) := by
      change _ = (Complex.exp (-m * ((t-s : ℝ) : ℂ)) • G (t-s)) * V *
        (Complex.exp (-m * ((t - (t-s) : ℝ) : ℂ)) • F (t - (t-s)))
      simp only [sub_sub_cancel, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.exp_add, mul_assoc]
      congr 2
      push_cast
      ring
    congr 1
    simp_rw [hPoint]
    exact hSwap Ψ
  have hConvEq : (∫ t in Ioi (0 : ℝ), posConvolution H F' mul volume t) =
      (∫ t in Ioi (0 : ℝ), H t) * (∫ t in Ioi (0 : ℝ), F' t) := by
    calc
      _ = ∫ t : ℝ in Ioi 0, ∫ s : ℝ in (0)..t, mul (H s) (F' (t-s)) :=
        setIntegral_congr_fun measurableSet_Ioi (fun _ ht => indicator_of_mem ht _)
      _ = _ := integral_posConvolution (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) hH hF mul
  have hHIntegral : (∫ t in Ioi (0 : ℝ), H t) = (∫ t in Ioi (0 : ℝ), G' t) * V :=
    (mul.flip V).integral_comp_comm hG
  change (∫ t in Ioi (0 : ℝ), F' t) = (∫ t in Ioi (0 : ℝ), G' t) +
    (∫ t in Ioi (0 : ℝ), G' t) * V * (∫ t in Ioi (0 : ℝ), F' t)
  calc
    _ = ∫ t in Ioi (0 : ℝ), G' t + posConvolution H F' mul volume t :=
      setIntegral_congr_fun measurableSet_Ioi hEq
    _ = _ := by rw [integral_add hG hC, hConvEq, hHIntegral]

end PAM4D
