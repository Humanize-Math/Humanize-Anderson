import FixedMass.PhysicalTerminalFinitePhaseAssembly

/-! The limiting signed Fourier covariance of a finite collection of
tests is the integral of the corresponding diagonal test densities. -/

open Function MeasureTheory PAM4D
open scoped BigOperators ComplexConjugate FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCovarianceIntegral_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalFourierComponentDiagonalFn (u : PhysicalFourierComponent) (x : UnitTorus) : ℝ :=
  modeComponentValue u.isImag
    (conj (torusOperatorModeFn 1 u.leftMode x)*torusOperatorModeFn 1 u.rightMode x)

def physicalTerminalCovarianceMass (ordinary : ℂ) (mixed : ℝ) (i j : Fin 2) : ℂ :=
  if i = 0 then if j = 0 then ordinary else (mixed : ℂ)
  else if j = 0 then (mixed : ℂ) else 1

private theorem ofReal_physicalFourierComponentDiagonalFn
    (a : PhysicalFourierComponent) (x : UnitTorus) :
    (physicalFourierComponentDiagonalFn a x : ℂ) =
      ∑ b : Fin 2, modeComponentCoeff a.isImag b *
        (conj (torusOperatorModeFn 1 (modeComponentSign a.leftMode b) x) *
          torusOperatorModeFn 1 (modeComponentSign a.rightMode b) x) := by
  rw [physicalFourierComponentDiagonalFn,ofReal_modeComponentValue_eq,Fin.sum_univ_two]
  have hOne : (1 : Fin 2) ≠ 0 := by decide
  simp only [modeComponentSign,↓reduceIte,hOne,torusOperatorModeFn_unit_neg,map_mul,starRingEnd_self_apply]

set_option maxHeartbeats 1500000 in
theorem physicalTerminalFiniteModeVariance_eq_integral {J : Type*} [Fintype J]
    (ordinary : ℂ) (mixed : ℝ) (tests : J → PhysicalFourierComponent) (w : J → ℝ) :
    physicalTerminalFiniteModeVariance ordinary mixed tests w =
      (∫ x, ∑ a : Fin 2 → J,
        physicalTerminalCovarianceMass ordinary mixed (tests (a 0)).species (tests (a 1)).species *
          ∏ i, (w (a i) * physicalFourierComponentDiagonalFn (tests (a i)) x : ℝ)).re := by
  classical
  let M (a : Fin 2 → J) := physicalTerminalCovarianceMass ordinary mixed (tests (a 0)).species (tests (a 1)).species
  let U (a : Fin 2 → J) (b : Fin 2 → Fin 2) (i : Fin 2) (x : UnitTorus) :=
    conj (torusOperatorModeFn 1 (physicalFourierSignArray tests a b i).1 x) *
      torusOperatorModeFn 1 (physicalFourierSignArray tests a b i).2 x
  let K (a : Fin 2 → J) (b : Fin 2 → Fin 2) (x : UnitTorus) :=
    physicalFourierSignWeight tests w a b * M a * ∏ i, U a b i x
  have hK (a b) : Integrable (K a b) := by
    refine (continuous_const.mul (continuous_finset_prod _ fun i _ ↦ ?_)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact (continuous_star.comp (lipschitzWith_torusOperatorModeFn (physicalFourierSignArray tests a b i).1).continuous).mul
      (lipschitzWith_torusOperatorModeFn (physicalFourierSignArray tests a b i).2).continuous
  have hC (a b) :
      physicalFourierSignWeight tests w a b *
        physicalTerminalModeCovarianceLimit ordinary mixed (tests (a 0)).species (tests (a 1)).species
          (fun i ↦ (physicalFourierSignArray tests a b i).1)
          (fun i ↦ (physicalFourierSignArray tests a b i).2) = ∫ x, K a b x := by
    unfold K
    rw [integral_const_mul]
    change physicalFourierSignWeight tests w a b * (M a * _) =
      physicalFourierSignWeight tests w a b * M a * ∫ x, ∏ i, U a b i x
    rw [mul_assoc]
    congr 2
    rw [← integral_torusCovarianceEndpointTest_diag (fun i ↦ (physicalFourierSignArray tests a b i).1)
      (fun i ↦ (physicalFourierSignArray tests a b i).2)]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      change (∏ i : Fin 2 × Bool, torusCovarianceEndpointTest _ _ i x) = ∏ i, U a b i x
      rw [← Finset.univ_product_univ]
      calc
        _ = ∏ i : Fin 2, ∏ j : Bool, torusCovarianceEndpointTest
            (fun v ↦ (physicalFourierSignArray tests a b v).1)
            (fun v ↦ (physicalFourierSignArray tests a b v).2) (i,j) x := Finset.prod_product _ _ _
        _ = _ := Finset.prod_congr rfl fun i _ ↦ by
          rw [Fintype.prod_bool]
          simp [torusCovarianceEndpointTest,U,mul_comm]
  unfold physicalTerminalFiniteModeVariance
  simp_rw [hC,← integral_finset_sum _ (fun b _ ↦ hK _ b)]
  rw [← integral_finset_sum _ (fun a _ ↦ integrable_finset_sum _ (fun b _ ↦ hK a b))]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ Finset.sum_congr rfl fun a _ ↦ by
    let c (i : Fin 2) (b : Fin 2) :=
      modeComponentCoeff (tests (a i)).isImag b *
        (conj (torusOperatorModeFn 1 (modeComponentSign (tests (a i)).leftMode b) x) *
          torusOperatorModeFn 1 (modeComponentSign (tests (a i)).rightMode b) x)
    have hProd (b : Fin 2 → Fin 2) : K a b x =
        (M a * ∏ i : Fin 2, (w (a i) : ℂ)) * ∏ i, c i (b i) := by
      simp only [K,c,physicalFourierSignWeight,Finset.prod_mul_distrib,U,physicalFourierSignArray]
      ring
    simp_rw [hProd]
    rw [← Finset.mul_sum,← Fintype.prod_sum]
    simp only [c,← ofReal_physicalFourierComponentDiagonalFn,← Finset.prod_mul_distrib,Complex.ofReal_prod,Complex.ofReal_mul,mul_assoc,M]

end
end FixedMass
