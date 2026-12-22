import PaperAlignment.FiniteAnchorComplete
import PaperAlignment.FiniteClock

/-! The finite-part proposition, on the very rule supplied as input.
There is no selection of a different rule to make the estimate hold. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open Method.Vary TwoLoop.Return.FinitePart
open scoped FixedMass NNReal ContDiff
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {P : ProbabilityMeasure Ω} (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β B : ℝ} {a : Seed.Plan β} {m : Method a.setup}

theorem finite_part_on_rule (g : Alarm.Family m) (hh : 103 < m.H)
    (hb : 0 < B) (hδ : a.δ ≤ β) (hu : β ≤ 1/100000000) :
    IsOpen (clockMatrix ⁻¹' interior) ∧ (0 : Lifts.MatrixData) ∈ clockMatrix ⁻¹' interior ∧
    ContDiffOn ℝ ∞ (paperCoefficient φ) (clockMatrix ⁻¹' interior) ∧
    (∀ z ∈ clockMatrix ⁻¹' interior,
       let Q := clockMatrix z
       Tendsto (fun ℓ => bubble φ ℓ Q - TwoLoop.Return.d₀/Real.sqrt (Matrix.of Q).det * Real.log ℓ)
         atTop (𝓝 (TwoLoop.Return.FinitePart.B φ Q)) ∧ paperCoefficient φ z =
           5/8 - TwoLoop.Return.FinitePart.B φ Q / (TwoLoop.Return.d₀/Real.sqrt (Matrix.of Q).det)) ∧
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, Gauge.MeasuredClocks W φ m B J R := by
  obtain ⟨ho,hz,hs,_,hf⟩ := paper_clock φ
  have hc : ClockFamily W φ m B := clock_family g hh hb hδ hu
  exact ⟨ho,hz,hs,hf,hc.measured hu hb g⟩

end Critical.Trajectory.Chart
