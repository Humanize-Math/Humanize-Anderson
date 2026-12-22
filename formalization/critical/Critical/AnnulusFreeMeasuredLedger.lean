import Critical.MeterSensorOuter
import Critical.AnnulusFreeMeasuredArcs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRateOfferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

variable {n : ℕ}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ

/- The ordinary column is supplied by the frequency-adapted restart. -/
open TwoLoop.Return.Difference

def MeasuredTrials (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (a b : ℝ) : Prop :=
  let z := h.geometry d.fit hg hq
  let p := z.budget h.ready
  ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
    ∀ j, ∀ _hj : j < p.J, let H := d.request p z.size x X j
      d.MeasuredArcs X j p.g H

def MeasuredLedger (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (n : ℕ) (J R K₀ K₁ K₂ : ℝ) : Prop :=
    let g := w.2.1.2.1
    let T := d.physicalReadings
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    ∀ a b, Matched (T.m 0) (T.b 0) C (leading w.2.1) N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum d.fit d.small d.room (1,a,b,0) 0 = 0 →
      |(r₀)^2*initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      d.MeasuredTrials h hg hq a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled d.fit d.small (le_refl (endIndex))
        let F := P.spectrum (h₀) d.room (r₀) x
        F 0 = 0 →
        P.varianceRow (h₀) d.room (r₀) x = 0 →
        Tangent.Match.project F = 0 → d.SweepHandoff n J R C x K₀ K₁ K₂


variable {d} {a b : ℝ} {h : Regime C N θ} {hg : 0 < w.2.1.2.1} {hq : w.2.1.2.1^2*N ≤ 64}
    {K₀ K₁ K₂ : ℝ}

theorem MeasuredTrials.sensor (p : d.MeasuredTrials h hg hq a b)
    (hm : MovingProbes m) (hs : d.Preserved)
    (hM : 0 < M) (hN : FreeSum.Shortage N θ M) : d.SensorTrials h hg hq a b := by
  intro x X j hj H
  exact (p x j hj).localArcs hm hs hM hN hg.le |>.checked

theorem MeasuredLedger.sensor (p : d.MeasuredLedger h hg hq n J R K₀ K₁ K₂)
    (hm : MovingProbes m) (hs : d.Preserved)
    (hM : 0 < M) (hN : FreeSum.Shortage N θ M) :
    d.SensorLedger h hg hq n J R K₀ K₁ K₂ := by
  intro a b hab ha he hf
  obtain ⟨t,z⟩ := p a b hab ha he hf
  exact ⟨t.sensor hm hs hM hN,z⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
