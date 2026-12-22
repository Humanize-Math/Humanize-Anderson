import PaperAlignment.CommonRecenterReading
import PaperAlignment.WaveAverageRepresent

/-! The off-diagonal entry read using the identity measuring symbol.
The same changed screened resolvent is used by Reference.measureAt. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Trajectory.FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {y : Contact (Space Ω) β}
open Waves Waves.Kernel
namespace Reference

def offAt (v : Reference y) (p : Grid 4) (ω : Space Ω) : ℝ :=
  (Waves.heat (Real.exp (-y.s)) p * Waves.heat (Real.exp (-y.s)) 0)⁻¹ *
    (⟪cosine p,v.R ω zeroMode⟫_ℂ).re

end Reference
end Critical.Shield.Reset
end
