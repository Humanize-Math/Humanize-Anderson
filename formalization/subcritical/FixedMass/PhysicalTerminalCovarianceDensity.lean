import FixedMass.PhysicalTerminalCovarianceIntegral

/-! The limiting terminal covariance is the quadratic polynomial in
the ordinary and noise diagonal test densities. -/

open Function MeasureTheory PAM4D
open scoped BigOperators ComplexConjugate FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCovarianceDensity_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalFourierDiagonalDensity {J : Type*} [Fintype J] (tests : J → PhysicalFourierComponent) (w : J → ℝ)
    (a : Fin 2) (x : UnitTorus) : ℝ :=
  ∑ j, if (tests j).species = a then w j * physicalFourierComponentDiagonalFn (tests j) x else 0

theorem continuous_physicalFourierComponentDiagonalFn (u : PhysicalFourierComponent) :
    Continuous (physicalFourierComponentDiagonalFn u) := by
  have hl := (lipschitzWith_torusOperatorModeFn u.leftMode).continuous
  have hr := (lipschitzWith_torusOperatorModeFn u.rightMode).continuous
  have h := (continuous_star.comp hl).mul hr
  cases hBool : u.isImag
  · unfold physicalFourierComponentDiagonalFn modeComponentValue
    simp only [hBool,Bool.false_eq_true,if_false]
    exact Complex.continuous_re.comp h
  · unfold physicalFourierComponentDiagonalFn modeComponentValue
    simp only [hBool,if_true]
    exact Complex.continuous_im.comp h

theorem continuous_physicalFourierDiagonalDensity {J : Type*} [Fintype J]
    (tests : J → PhysicalFourierComponent) (w : J → ℝ) (a : Fin 2) :
    Continuous (physicalFourierDiagonalDensity tests w a) := by
  unfold physicalFourierDiagonalDensity
  refine continuous_finset_sum _ (fun j _ ↦ ?_)
  by_cases h : (tests j).species = a
  · simpa only [if_pos h] using continuous_const.mul (continuous_physicalFourierComponentDiagonalFn (tests j))
  · simpa only [if_neg h] using (continuous_const : Continuous (fun _ : UnitTorus ↦ (0 : ℝ)))

set_option maxHeartbeats 1300000 in
theorem physicalTerminalFiniteModeVariance_eq_densities {J : Type*} [Fintype J]
    (ordinary : ℂ) (mixed : ℝ) (tests : J → PhysicalFourierComponent) (w : J → ℝ) :
    let D := physicalFourierDiagonalDensity tests w
    physicalTerminalFiniteModeVariance ordinary mixed tests w =
      ∫ x, ordinary.re * (D 0 x)^2 + 2*mixed*D 0 x*D 1 x + (D 1 x)^2 := by
  intro D
  rw [physicalTerminalFiniteModeVariance_eq_integral]
  let M (a b : J) := physicalTerminalCovarianceMass ordinary mixed (tests a).species (tests b).species
  let X (j : J) (x : UnitTorus) := w j * physicalFourierComponentDiagonalFn (tests j) x
  let MSum (x : UnitTorus) := ∑ a : Fin 2 → J, M (a 0) (a 1) * ((∏ i, X (a i) x) : ℝ)
  have hInt : Integrable MSum := by
    refine (continuous_finset_sum _ fun a _ ↦ continuous_const.mul (Complex.continuous_ofReal.comp ?_)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact continuous_finset_prod _ fun i _ ↦
      continuous_const.mul (continuous_physicalFourierComponentDiagonalFn (tests (a i)))
  change (∫ x, MSum x).re = _
  have hRe : (∫ x, MSum x).re = ∫ x, (MSum x).re := (integral_re hInt).symm
  rw [hRe]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    let H (i : Fin 2) (j : J) := if (tests j).species = i then X j x else 0
    have hPair (a b : J) : (M a b).re * (X a x * X b x) =
        ordinary.re * H 0 a * H 0 b + mixed * (H 0 a * H 1 b + H 1 a * H 0 b) + H 1 a * H 1 b := by
      unfold M H
      generalize (tests a).species = i
      generalize (tests b).species = j
      fin_cases i <;> fin_cases j <;> norm_num [physicalTerminalCovarianceMass] <;> ring
    change (MSum x).re = _
    unfold MSum
    rw [← (finTwoArrowEquiv J).symm.sum_comp (fun a ↦ M (a 0) (a 1) * ((∏ i, X (a i) x) : ℝ)),
      Fintype.sum_prod_type]
    simp only [Complex.re_sum,Fin.prod_univ_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    change (∑ a : J, ∑ b : J, (M a b).re * (X a x * X b x)) = _
    simp_rw [hPair]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
    change ordinary.re * (∑ j, H 0 j) * (∑ j, H 0 j) +
      mixed * ((∑ j, H 0 j)*(∑ j, H 1 j) + (∑ j, H 1 j)*(∑ j, H 0 j)) +
      (∑ j, H 1 j)*(∑ j, H 1 j) = _
    change ordinary.re * D 0 x * D 0 x +
      mixed * (D 0 x * D 1 x + D 1 x * D 0 x) + D 1 x * D 1 x = _
    ring

end
end FixedMass
