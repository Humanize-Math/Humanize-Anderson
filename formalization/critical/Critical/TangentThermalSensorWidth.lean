import Critical.TransitFixedRitz
import Critical.MeterManySteps

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalSensorWidthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge

/-- Width required for the energy estimate, chosen before the collar radius.
The actual width depends on the gap and the fixed amplification of a method. -/
def sensorWidth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (K : ℝ) :=
  (4*(max 0 (historyExponent m + 22)+56)+4) /
    (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose

theorem sensorWidth_eq {r : Plan β} {v : Method r.setup}
    (hδ : q.setup.δ = r.setup.δ) (ha : amplification m = amplification v)
    (hl : q.setup.loss.K = r.setup.loss.K) :
    sensorWidth W φ m B K = sensorWidth W φ v B K := by
  have he {δ δ' : ℝ} (hd : 0 < δ) (hd' : 0 < δ') (h₁ : δ = δ') :
      (frozen_ritz (W:=W) (φ:=φ) (B:=B) hd zero_lt_one K).choose_spec.choose =
      (frozen_ritz (W:=W) (φ:=φ) (B:=B) hd' zero_lt_one K).choose_spec.choose := by
    subst δ'
    rfl
  unfold sensorWidth historyExponent
  rw [ha,hl,he q.setup.pos r.setup.pos hδ]

end Gauge
end Critical.Shield.Method.Vary
