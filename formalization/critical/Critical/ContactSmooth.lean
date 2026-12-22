import Critical.ContactReality
import Critical.ContactLift
import Critical.ContactChecks

/-! Mean and centered estimates on the actual physical kernels.
The integrability and the Fourier formula are consequences of the
construction. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)

structure MeanChecks (y : Contact Ω δ) (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
    (g K : ℝ) : Prop where
  mass : (∫ x, |Source.displacement (y.expected Q b) x| ∂Source.cellMeasure) ≤ K/4*g^(29/16:ℝ)
  distance : (∫ x, squareSum x * |Source.displacement (y.expected Q b) x|
    ∂Source.cellMeasure) ≤ y.S*g

def Integrals (g K : ℝ) : Prop :=
  y.MeanChecks Q b g K ∧ Nonempty (y.SpatialChecks Q b g K)

variable {y Q b} {g K : ℝ}

theorem MeanChecks.smooth (h : y.MeanChecks Q b g K) (ha : y.a = matrixHeat b.G b.cube)
    (hr : ∀ ω, Shield.Alarm.Reflects (y.T ω)) : b.SmoothMean g K := by
  have hc := y.expected_continuous Q b
  exact ⟨Source.cellMeasure,Source.displacement (y.expected Q b),
    Source.displacement_integrable hc,Source.displacement_second hc,h.mass,h.distance,
    fun k => (y.expected_formula Q b k).trans
      ((Source.mean_relative hc (y.expected_real Q b ha hr) k).trans (Source.displacement_eq hc k))⟩

theorem Integrals.interior (h : y.Integrals Q b g K) (hg : 0 < g)
    (ha : y.a = matrixHeat b.G b.cube) (hr : ∀ ω, Shield.Alarm.Reflects (y.T ω)) :
    Nonempty (InteriorKernels b g K) := by
  obtain ⟨hm,⟨hs⟩⟩ := h
  exact hs.interior hg ha (hm.smooth ha hr)

end Critical.Trajectory.FirstContact.Contact
