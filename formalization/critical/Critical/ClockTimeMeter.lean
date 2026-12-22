import Critical.ClockTimeOrder
import Critical.ClockTimeTests

/-! The clock and the ten upper triangular entries can be
tracked using separate instruments on each integer strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


structure MeterTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop where
  scalar : Nonempty (Instrument W φ m B J R N r 1
    (fun {_} g x j => g.observedClock x j (-N/100)))
  entries : ∀ i l : Fin 4, i ≤ l → Nonempty (Instrument W φ m B J R N r N
    (fun {_} g x j => g.observedMatrix x j (-N/100) i l))

theorem MeterTests.instrument (h : MeterTests W φ m B J R N r)
    (hs : Gauge.Shift W φ m B J R N ((r.K/N)/2)) :
    InstrumentTests W φ m B J R N r :=
  ⟨h.scalar,h.entries,hs⟩

end Critical.Shield.Method.Vary
