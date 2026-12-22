import Critical.MeterSensorTransfer

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterSensorTrialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Critical.Shield.Frozen
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

variable (h : s.Room w)


theorem sensor_prefilter (hj : j < s.grid.k) (z : ℕ → Ω) {f : UnitTorusL2}
    {τ C : ℝ} {hτ : 0 < τ} (ht : τ ≤ s.grid.t (j+1)/16)
    (hf : Shot.Prefilter hτ C 0 f) :
    Shot.Prefilter hτ ((1+4/(10*q.setup.δ))*C) 0 (h.sensorInput hj z f) :=
  Reference.prefilter h hj z h.frozen_above f ht hf

theorem sensor_ritz (hj : j < s.grid.k) (z : ℕ → Ω) {f : UnitTorusL2}
    {ε : ℝ} {S : Set UnitTorus}
    (ht : Local.Ritz (decisionMatrix) (h.frozenLayer j z) (s.grid.t (j+1)) ε S Set.univ f) :
    Local.Ritz h.symbol (h.layer j z) (s.grid.t (j+1)) ε S Set.univ (h.sensorInput hj z f) := by
  rw [← h.layer_sensor hj.le] at ht
  exact ht.transfer_sensor (s.grid.pos _) (hd₀) (h.gap hj z) h.frozen_above
    ((h.stage j).symmetric (restore W z)) (h.sensor_solve hj z f)
    (h.face_solve hj z (h.sensorInput hj z f))

end Room

end Gauge
end Critical.Shield.Method.Vary
