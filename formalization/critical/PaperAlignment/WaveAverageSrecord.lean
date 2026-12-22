import PaperAlignment.WaveAverageQtransfer
import PaperAlignment.WaveAverageSmove
import PaperAlignment.WaveAverageSreal

/-! The estimates on the actual physical law at any recorded section.
One uses v.G = I for the physical measurement. The test normalization
itself is always that of the identity. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} {q : Plan β} (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
  (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ) (u : SectionAt r)
local notation "Y₀" => recordContact W φ m p r h ht hp hd u
variable (v : Reference (recordContact W φ m p r h ht hp hd u))

open Stay.Source.EndpointKernel Waves Waves.Kernel

def recordWidth {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1/4) : Waves.Kernel.Width v.changed where
  G := p.G
  cube := matrixCube_of_upper p.symm p.cube
  t := 4*σ*(Y₀).S
  pos := mul_pos (by positivity) (Y₀).positive
  upper := mul_le_of_le_one_left (Y₀).positive.le (by linarith)


end Critical.Shield.Reset.Comparison
end
