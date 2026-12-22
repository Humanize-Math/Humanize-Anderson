import PaperAlignment.SingleWavePlan

/-! No change in the spectral exclusion budget. -/
noncomputable section
namespace Critical.Readout.LocalPlan.Wave
open Filter MeasureTheory Finset FixedMass PAM4D Modes

set_option maxHeartbeats 85000
variable {c : ℝ} {d : LocalPlan c} (e : d.Wave)

theorem prices (j : ℕ) :
    d.rates.B = e.rates.B ∧ d.rates.t = e.rates.t ∧
      d.rates.tolerance j = e.rates.tolerance j := by
  simp only [Rates.tolerance,LocalPlan.Wave.rates,LocalPlan.rates,and_self]

end Critical.Readout.LocalPlan.Wave
