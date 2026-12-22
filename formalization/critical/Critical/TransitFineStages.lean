import Critical.TransitFineSpine
import Critical.ScoreHeatCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineStagesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot.Sparse

namespace Slice

structure Stages (s : Gauge W φ m B A) (K c : ℝ) : Prop where
  regular : Wall s K
  cap : 1600*Board.sensorCost q K/β ≤ A
  length : 4000000 ≤ A
  decay : Shot.Threshold q 0 (5*A/4)
  margin : Clearance A 0 c

theorem stages {H : ℝ} (h : HeatSource W φ m B H) (d : Alarm.Family m) :
    ∃ K : ℝ, ∀ c : ℝ, ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A, Stages s K c := by
  obtain ⟨K,hw,hl⟩ := h.probes
  obtain ⟨u,hu⟩ := hl.exists
  have hk : 0 ≤ K := (norm_nonneg _).trans (hu 0 0)
  obtain ⟨U,ht⟩ := walls W φ m B zero_lt_one K hk hw hl d
  refine ⟨U,fun c => ?_⟩
  have hv : Tendsto (fun A : ℝ => 5*A/4) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 5)).atTop_div_const (by norm_num)
  filter_upwards [ht, eventually_ge_atTop (1600*Board.sensorCost q U/β),
    eventually_ge_atTop (4000000:ℝ),hv.eventually (Shot.threshold q 0),clearance 0 c]
      with A hd hu ha ht hc s
  exact ⟨hd s,hu,ha,ht,hc⟩

end Slice

end Gauge
end Critical.Shield.Method.Vary
