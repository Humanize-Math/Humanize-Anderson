import PaperAlignment.PowerMicroObservation

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open Alarm.OffBall.Source
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem observed_basis {x : State} {rates : Contact.Rates}
    (hx : Trajectory.Body.Safe β J A x)
    (hi : Inward (s.sample x) P R (rates.height φ β J))
    (hf : Through (s.sample x) P (-β*A) R) (hj : j < s.grid.k) :
    ObservedRecord W φ q m 2 B J rates (s.sample x) j := by
  have he : s.grid.k = (s.sample x).r.k := (s.mesh_indices x).1
  have hstop : (s.sample x).r.logPoint (s.sample x).r.k = -β*A := final_radius (s.sample x)
  exact full_observation (a:=s.sample x) (A:=A) (rates:=rates) (s.valid hx) hi hf hstop (hj.trans_eq he)
end Critical.Shield.Method.Vary.Gauge.Room
end
