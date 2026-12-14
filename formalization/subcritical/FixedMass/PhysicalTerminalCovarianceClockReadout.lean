import FixedMass.PhysicalTerminalCovarianceBudget
import FixedMass.PhysicalTerminalOrdinaryCovariance
import FixedMass.PhysicalValidCovarianceMass
import FixedMass.PhysicalThirdDefectCutoffRadius

/-! The covariance controlled at the end of the actual screening clock
is the constant Fourier-mode variance used in the terminal comparison. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalCovarianceClockReadoutUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem physicalTerminalCovarianceClock_mass_eq_testedVariance
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c B ε : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c)
    (hB : 0 ≤ B) (hε : 0 < ε) (hπ : 2*Real.pi*terminalPhysicalRadius ε ≤ 1)
    (hTime : 4*(α*(terminalPhysicalRadius ε)^2) ≤ 1)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength counterterm : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) :
    let μ := physicalScreeningProductLaw P (logCutoff ε) q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    let r := terminalPhysicalRadius ε
    let hr := terminalPhysicalRadius_pos ε
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hB strength ε counterterm q
    let X (p : Ω × (Fin n → UnitTorusCandidate)) := torusOperatorKernelCoeff (V 0 p) 0 0
    (∀ p, physicalScreeningGapAt m hm hr δ (U.operator (validScreeningSample p))) →
    physicalArityFullMass μ ht (ordinaryEffectivePath hm (c*ε) U.operator (terminalPhysicalClock c ε)) 2 =
      physicalTestedCovariance μ X X := by
  intro μ U r hr ht V X hGap
  let e := coarseCovarianceOrder
  have hr₀ : 0 < c*ε := mul_pos hc hε
  have hOp : ordinaryEffectivePath hm (c*ε) U.operator (terminalPhysicalClock c ε) = V 0 :=
    ordinaryEffectivePath_eq_atRadius hm hr₀ hr U.operator _ (terminalPhysicalClock_radius_eq hc hε)
  have hRel : (∫ z,physicalRelativeCumulant μ ht (fun _ : Fin 2 ↦ V 0) e z) =
      physicalArityFullMass μ ht (V 0) 2 :=
    integral_physicalRelativeCovariance_eq_arityFullMass_of_validGap φ W hm hr ht hδ hB hε strength counterterm
      (logCutoff ε) q hGap
  have hGap' : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p) := by
    filter_upwards [ae_validScreeningSample_eq P (logCutoff ε) q] with p hp
    simpa only [hp,id_eq] using hGap p
  rw [hOp,← hRel]
  exact integral_physicalRelativeOrdinaryCumulant_eq_testedVariance hm hδ hα hr hB hε
    (terminalPhysicalRadius_le_one ε) hπ hTime φ W strength counterterm (logCutoff ε) q e hGap'

end FixedMass
