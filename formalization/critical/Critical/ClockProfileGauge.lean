import Critical.BornGauge
import Critical.ClockProfileTrack

/-! Physical clock observations for a mounted gauge. The retained subarcs
all come from the same course and the original product probability law. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profileGaugeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

def Observed (s : Gauge W φ m B L) (x : State) (e : TwoLoop.Endpoint) (K N δ : ℝ) : Prop :=
  ∃ (scope : Course (Space Ω) m → Prop) (v : Visit (supply P) scope),
    v.p = s.sample x ∧
    ∃ (r : v.Retained) (C : ℝ)
      (p : TwoLoop.Physical.Track r (Trajectory.Body.G x) (1/(16*Real.pi^2)) C N K δ),
      p.run = e.run

theorem Observed.observe {δ : ℝ} (h : s.Observed x e K N δ) :
    Nonempty (e.run.Observations K N δ) := by
  obtain ⟨_,_,_,_,_,p,hp⟩ := h
  rw [← hp]
  exact ⟨p.observations⟩

end Gauge
end Critical.Shield.Method.Vary
