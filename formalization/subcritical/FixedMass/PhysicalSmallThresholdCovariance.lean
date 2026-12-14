import FixedMass.PhysicalArityMassModels
import FixedMass.PhysicalCumulantValidMarks
import FixedMass.PhysicalThirdDefectCutoffRadius

/-! The ordinary full two-point mass is the covariance of the actual
constant-mode pairing used by the screened linear Chernoff argument. -/

open Filter Function MeasureTheory PAM4D
open scoped FixedMass

noncomputable section
namespace FixedMass

theorem physicalArityFullMass_congr_radius_time {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {α r R : ℝ} (hα : 0 < α) (hr : 0 < r) (hR : 0 < R) (h : r=R)
    (V : Ω → UnitTorusOperator) (k : ℕ) :
    physicalArityFullMass μ (mul_pos hα (sq_pos_of_pos hr)) V k =
      physicalArityFullMass μ (mul_pos hα (sq_pos_of_pos hR)) V k := by
  subst R
  rfl

set_option maxHeartbeats 1300000 in
theorem physicalArityFullMass_ordinary_eq_covariance_atRadius
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r₀ r δ t : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hr : 0 < r) (ht : 0 < t) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω) {N : ℕ} (q : Fin N → ScreeningRadius) (L v : ℝ)
    (hRadius : Real.exp v*r₀=r)
    (hGap : ∀ p, physicalScreeningGapAt m hm hr δ ((physicalScreeningValidOnProduct hm U q).operator p)) :
    let μ := physicalScreeningProductLaw P L q
    let R := physicalScreeningOnProduct m hm U q
    let V := effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) ∘ R.operator
    let X p := kernelPair (V p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    physicalArityFullMass μ ht (ordinaryEffectivePath hm r₀ R.operator v) 2 = physicalTestedCovariance μ X X := by
  intro μ R V X
  let R' := physicalScreeningValidOnProduct hm U q
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let V' := effectivePotential K ∘ R'.operator
  let X' p := kernelPair (V' p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
  let a := δ/r^2
  have ha : 0 < a := div_pos hδ (sq_pos_of_pos hr)
  let M := R'.bound+R'.bound^2*a⁻¹
  have hM : 0 ≤ M := add_nonneg R'.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr ha.le))
  have hMeas (f : UnitTorusL2) : Measurable (fun ω ↦ V' ω f) :=
    measurable_effectivePotential_total_apply R'.operator R'.bound_nonneg R'.operator_norm_le
      R'.operator_measurable m (r^2) hm (pow_pos hr 2) f
  have hVB (p : Ω × (Fin N → UnitTorusCandidate)) : ‖V' p‖ ≤ M :=
    ((effective_fields_norm_le hm (pow_pos hr 2) ha _ (R'.operator_inner_symmetric p) (hGap p)).1).trans
      (add_le_add (R'.operator_norm_le p)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (R'.operator_norm_le p) 2)
          (inv_nonneg.mpr ha.le)))
  have hValid : V' =ᵐ[μ] V := (ae_validScreeningSample_eq P L q).mono fun p h ↦ by
    change (effectivePotential K (R'.operator p)) = effectivePotential K (R.operator p)
    rw [physicalScreeningValidOnProduct_operator,h]
    rfl
  have hCum : physicalArityFullMass μ ht V' 2 = physicalArityFullMass μ ht V 2 := by
    unfold physicalArityFullMass
    rw [physicalHeatCumulant_congr_ae μ ht (fun _ : Fin 2 ↦ V') (fun _ : Fin 2 ↦ V) (fun _ ↦ hValid)]
  have hX : X' =ᵐ[μ] X := hValid.mono fun _ h ↦ congrArg
    (fun V ↦ kernelPair V (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)) h
  have hCov : physicalTestedCovariance μ X' X' = physicalTestedCovariance μ X X := by
    unfold physicalTestedCovariance
    rw [integral_congr_ae (hX.mul hX),integral_congr_ae hX]
  rw [ordinaryEffectivePath_eq_atRadius hm hr₀ hr R.operator v hRadius,← hCum]
  exact (physicalArityFullMass_two_eq_testedCovariance μ ht hM V' hMeas hVB).trans hCov

end FixedMass
