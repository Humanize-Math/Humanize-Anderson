import FixedMass.PhysicalCovarianceAnchor
import FixedMass.PhysicalHeatCumulantMass
import FixedMass.PhysicalVarianceFlow

/-! Identification of the covariance mass used by §5.1 with the
constant-mode variance transported in §4. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem integral_physicalCoarseRelativeCovariance_eq_zeroMode
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r δ α B ε : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ) (hα : 0 < α)
    (hB : 0 ≤ B) (hε : 0 < ε) (hr₁ : r ≤ 1) (hπr : 2 * Real.pi * r ≤ 1)
    (hTime : 4 * (α * r ^ 2) ≤ 1) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
    (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    let V := fun p ↦ effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let X (p : Ω × (Fin n → UnitTorusCandidate)) :=
      kernelPair (V p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (∫ z, physicalRelativeCumulant μ ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder z) =
      physicalTestedCovariance μ X X := by
  intro μ U hGap V ht X
  let e := torusOperatorMode 1 (0 : Grid 4)
  let ψ : C(UnitTorus × UnitTorus, ℝ) := 1
  let Z := physicalFullKernelCellPairing ht V ψ univ
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  have hX (p : Ω × (Fin n → UnitTorusCandidate)) : X p = ⟪e,V p e⟫_ℂ := by
    simp only [X,kernelPair,e,torusOperatorFourierBasis_apply]
  have hV : Measurable (fun p ↦ V p e) :=
    (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) e).fst
  have hXm : Measurable X := by
    rw [funext hX]
    exact (innerSL ℂ e).measurable.comp hV
  have hK (p : Ω × (Fin n → UnitTorusCandidate)) :
      (∫ z, physicalHeatSmoothedKernel ht (V p) z ∂(volume : Measure UnitTorus).prod volume) = X p := by
    rw [integral_physicalHeatSmoothedKernel_eq_constant,hX]
  have hZ (p : Ω × (Fin n → UnitTorusCandidate)) : Z p = (X p).re := by
    have hI : Integrable (physicalHeatSmoothedKernel ht (V p)) ((volume : Measure UnitTorus).prod volume) :=
      (continuous_physicalHeatSmoothedKernel ht (V p)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h := integral_re (𝕜 := ℂ) hI
    rw [hK] at h
    simpa only [Z,ψ,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ,ContinuousMap.one_apply,one_mul] using h
  have hReal : (fun p ↦ (Z p : ℂ)) =ᵐ[μ] X := by
    filter_upwards [hGap] with p hp
    rw [← hK p]
    simp only [Z,ψ,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ,ContinuousMap.one_apply,one_mul]
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun z ↦
      physicalHeatSmoothedKernel_effectivePotential_real hm hδ hr ht U p hp z.1 z.2)
  have hZMeas : Measurable Z := by
    rw [funext hZ]
    exact Complex.continuous_re.measurable.comp hXm
  have hZLp : MemLp Z 2 μ := by
    apply MemLp.of_bound hZMeas.aestronglyMeasurable (‖e‖^2 * (U.bound+U.bound^2*(δ/r^2)⁻¹))
    filter_upwards [hGap] with p hp
    rw [hZ]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [hX]
    have hA := (effective_fields_norm_le hm (pow_pos hr 2) (div_pos hδ (sq_pos_of_pos hr))
      (U.operator p) (U.operator_inner_symmetric p) hp).1
    have hOp₀ : 0 ≤ U.bound := U.bound_nonneg
    have hOp := U.operator_norm_le p
    have hA' : ‖V p‖ ≤ U.bound+U.bound^2*(δ/r^2)⁻¹ :=
      hA.trans (add_le_add hOp (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hOp 2) (inv_nonneg.mpr (div_nonneg hδ.le (sq_nonneg _)))))
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hA' (norm_nonneg _)))
      (norm_nonneg _)).trans_eq (by ring))
  have hAnchor := variance_physicalCoarsePairing_eq_anchored hm hr hδ hα hB hε hr₁ hπr hTime φ W
    strength C L q ψ univ MeasurableSet.univ hGap
  have hEq : (variance Z μ : ℂ) = ∫ z, physicalRelativeCumulant μ ht
      (fun _ : Fin 2 ↦ V) coarseCovarianceOrder z := by
    simpa only [Z,ψ,anchoredCoarseCovarianceTest,mem_univ,and_self,if_true,ContinuousMap.one_apply,
      one_mul,Complex.ofReal_one,integral_const,measureReal_univ_eq_one,one_smul] using hAnchor
  rw [← hEq,variance_def' hZLp,physicalTestedCovariance,Complex.ofReal_sub,Complex.ofReal_pow,
    ← integral_complex_ofReal,← integral_complex_ofReal]
  have hM : (∫ p, (Z p : ℂ) ∂μ) = ∫ p, X p ∂μ := integral_congr_ae hReal
  rw [hM]
  simp only [pow_two,Pi.mul_apply,Complex.ofReal_mul]
  congr 1
  exact integral_congr_ae (hReal.mono fun p hp ↦
    congrArg (fun z : ℂ ↦ z*z) hp)

end FixedMass
