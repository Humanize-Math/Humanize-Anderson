import FixedMass.PhysicalHeatKernelCellDecay
import FixedMass.PhysicalEffectiveKernelReal
import FixedMass.KernelVarianceIntegral
import FixedMass.EffectiveScreeningLaw

/-! Literal variance of the tested physical kernel, including when
the first spatial variable is confined to a union of boundary strips. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem variance_physicalFullKernelCellPairing_eq_covariance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r δ t : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ) (ht : 0 < t)
    (U : ScreeningPotentialSection Ω)
    (hGap : ∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) :
    let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
    let V := fun p ↦ effectivePotential K (U.operator p)
    let F (z : UnitTorus × UnitTorus) (p : Ω) := physicalHeatSmoothedKernel ht (V p) z
    let μ := (volume : Measure UnitTorus).prod volume
    let ν := μ.restrict (S ×ˢ univ)
    (variance (physicalFullKernelCellPairing ht V ψ S) P : ℂ) =
      ∫ z : (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus),
        (ψ z.1 : ℂ) * (ψ z.2 : ℂ) * kernelTwoPointCumulant P F z ∂ν.prod ν := by
  intro K V F μ ν
  let M := U.bound * r ^ 2
  have hM : 0 ≤ M := mul_nonneg U.bound_nonneg (sq_nonneg r)
  let M' := (M + M^2/δ)/r^2
  have hM' : 0 ≤ M' := by dsimp only [M']; positivity
  have hM₀ : U.bound ≤ M/r^2 := by
    dsimp only [M]
    rw [mul_div_cancel_right₀ _ (pow_pos hr 2).ne']
  obtain ⟨A,hA,hHeat⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hBound : ∀ᵐ ω ∂P, ∀ z, ‖F z ω‖ ≤ A*M' := by
    filter_upwards [hGap] with ω hω
    intro z
    exact (hHeat (V ω) z).trans (mul_le_mul_of_nonneg_left
      (effectivePotential_norm_le_of_scaled_gap hm hr hδ hM U ω hM₀ hω) hA)
  have hReal : ∀ᵐ ω ∂P, ∀ z, ((F z ω).re : ℂ) = F z ω := by
    filter_upwards [hGap] with ω hω
    rintro ⟨x,y⟩
    exact physicalHeatSmoothedKernel_effectivePotential_real hm hδ hr ht U ω hω x y
  have hMeas : Measurable (uncurry F) :=
    measurable_physicalHeatKernelField ht V (fun f ↦ (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst)
  exact variance_integral_kernel_eq_tested_cumulant P ν F hMeas ψ ψ.continuous.measurable
    (norm_nonneg ψ) (fun z ↦ ψ.norm_coe_le_norm z) hBound hReal

end FixedMass
