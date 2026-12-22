import PaperAlignment.PowerMicroTrusted

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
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

open scoped ContinuousMap
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem price_from_same {a b : Course (Space Ω) m}
    (he : a = b) (hr : Alarm.Regular b) (hu : priorSafe b P b.r.k) (hh : b.i.length = A)
    (hj : j < a.r.k) (i : Fin (a.r.tiles j).n) :
    (supply P).real (a.site j i).relaxed ≤ Real.exp (-(β/2)*A) := by
  subst b
  exact (relaxed_price (P:=P) (m:=m) (a:=a) (j:=j) hu hr hj i).trans_eq
    (congrArg (fun t => Real.exp (-(β/2)*t)) hh)
end Critical.Shield.Method.Vary.Gauge.Room
end
