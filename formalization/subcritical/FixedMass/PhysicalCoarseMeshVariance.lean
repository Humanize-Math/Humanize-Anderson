import FixedMass.PhysicalCoarseCovarianceMass
import FixedMass.PhysicalCoarseCovarianceBounds
import FixedMass.PhysicalHeatKernelCellAssembly
import FixedMass.CoreStripCellAssembly

/-! The diagonal variance approximation uses the centered observable
from the MGF and the exact physical constant-mode variance. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem variance_centeredKernelStatistic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : Integrable F μ) :
    variance (centeredKernelStatistic μ F) μ = variance F μ := by
  have hMean : (∫ p, centeredKernelStatistic μ F p ∂μ) = 0 := by
    unfold centeredKernelStatistic
    rw [integral_sub hF (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,sub_self]
  have hMeas : AEMeasurable (centeredKernelStatistic μ F) μ :=
    (hF.aestronglyMeasurable.sub aestronglyMeasurable_const).aemeasurable
  rw [variance_of_integral_eq_zero hMeas hMean,
    variance_eq_integral hF.aestronglyMeasurable.aemeasurable]
  rfl

set_option maxHeartbeats 1300000 in
theorem variance_physicalCoarseCenteredPairing_diagonal_error_zeroMode
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r δ α B ε A : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ) (hα : 0 < α)
    (hB : 0 ≤ B) (hε : 0 < ε) (hr₁ : r ≤ 1) (hπr : 2 * Real.pi * r ≤ 1)
    (hTime : 4 * (α * r ^ 2) ≤ 1) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (hA : 0 ≤ A)
    (hTest : ∀ z : Fin 3 → UnitTorus,
      (∫ x : UnitTorus, |anchoredCoarseCovarianceTest ψ univ x z - ψ (x,x)^2|) ≤
        A * uvVertexDiameter (Fin.cons 0 z)) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
    (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    let V := fun p ↦ effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let Y := physicalFullKernelCellPairing ht V ψ univ
    let Z := centeredKernelStatistic μ Y
    let X (p : Ω × (Fin n → UnitTorusCandidate)) :=
      kernelPair (V p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    let Cov := physicalRelativeCumulant μ ht (fun _ ↦ V) coarseCovarianceOrder
    ∀ {D : ℝ}, 0 ≤ D → (∀ z, ‖Cov z‖ ≤ D) →
    ‖(variance Z μ : ℂ) - ((∫ x : UnitTorus, ψ (x,x)^2 : ℝ) : ℂ) * physicalTestedCovariance μ X X‖ ≤
      (A*r) * ∫ z, uvScaledExteriorWeight r 8 z * ‖Cov z‖ := by
  intro μ U hGap V ht Y Z X Cov D hD hCov
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  have hMeas : Measurable Y := measurable_physicalFullKernelCellPairing ht V
    (fun f ↦ (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst) ψ univ
  obtain ⟨B₀,γ,hB₀,hγ,hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  have hY : Integrable Y μ := by
    let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
    have hL : ∀ᵐ p ∂μ, ‖Y p‖ ≤ ‖ψ‖*(B₀*r⁻¹^6) := by
      filter_upwards [hGap] with p hp
      have h := hDecay hr hr₁ hπr hTime U p hp
      simp only [Y,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ]
      have hI := norm_integral_le_of_norm_le_const (μ := ν)
        (f := fun z ↦ ψ z*(physicalHeatSmoothedKernel ht (V p) z).re)
        (C := ‖ψ‖*(B₀*r⁻¹^6)) (ae_of_all _ fun z ↦ by
          rw [norm_mul,Real.norm_eq_abs ((physicalHeatSmoothedKernel ht (V p) z).re)]
          have hExp : Real.exp (-γ*(dist z.1 z.2/r)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
              (div_nonneg dist_nonneg hr.le))
          exact mul_le_mul (ψ.norm_coe_le_norm z) ((Complex.abs_re_le_norm _).trans
            ((h z.1 z.2).trans (mul_le_of_le_one_right (by positivity) hExp))) (abs_nonneg _) (norm_nonneg _))
      simpa only [measureReal_univ_eq_one,mul_one] using hI
    exact (integrable_const _).mono' hMeas.aestronglyMeasurable hL
  have h := variance_physicalCoarsePairing_diagonal_error_of_integrated_test hm hr hδ hα hB hε hr₁ hπr hTime
    φ W strength C L q ψ hA hTest hGap hD hCov
  rw [show variance Z μ = variance Y μ from variance_centeredKernelStatistic hY]
  rwa [← integral_physicalCoarseRelativeCovariance_eq_zeroMode hm hr hδ hα hB hε hr₁ hπr hTime
    φ W strength C L q hGap]

end FixedMass
