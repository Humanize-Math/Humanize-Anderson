import Critical.AnnulusPowerSpin
import Critical.AnnulusPowerSupply
import Critical.AnnulusFreeGradientTerminal
import Critical.MeterSensorSignals
import Critical.MeterSensorCandidate
import Critical.TangentDuoTurnField

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardOrdinaryActualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "h₀" => d.room.self_of_nhds
local notation "rad" => Tangent.Radii.radius N A θ
local notation "i₀" => level s N θ j
local notation "D₄" => Real.exp (-256*((historyExponent m+65)*A))


open Alarm.OffBall Room
variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Ordinary sensor and heat columns at every mesh site, with a single
choice of weight valid for all subsequent mesh refinements. -/
theorem SensorSetup.single_samples16 {u : ℝ} (h : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ n : ℕ, ∀ᶠ N in atTop,
    ∀ {M A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j} (hj : j ≤ Tangent.Radii.count N A θ),
      ∀ {κ : ℝ}, 0 < κ → κ ≤ b → d.SingleData hj n κ := by
  obtain ⟨hc,hs⟩ := Room.power_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) h.spatial_plus hT hh hδ hβ
  exact observed_single W φ m hB family K ((le_max_right _ _).trans h.width)
    h.localized hs (sensor_jets W φ m B) hc hT hh hδ hβ hg

/-- At the final face the polynomial bound includes the exact ceiling,
while the beam tests use strictly earlier faces. -/
theorem SensorSetup.terminal_samples16 {u : ℝ} (h : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    GradientPlates W φ m B K ∧ TerminalPatterns W φ m B K := by
  obtain ⟨hc,hs⟩ := Room.power_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) h.spatial_plus hT hh hδ hβ
  have hw : sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans h.width
  have ha : DecisionJets W φ m B := sensor_jets W φ m B
  have hu : TerminalMoments W φ m B K := measured_moments16 W φ m hB family K hs hc hT hh hδ hβ ha hw h.localized
  exact ⟨Room.terminal_polynomial W φ m hB family K h.spatial_plus hT hh hδ hβ ha hw
    h.localized hu,Room.terminal_patterns16 W φ m hB family K hs hc hT hh hδ hβ ha hw
      h.localized (Room.charged_horizon W φ m hB family K hc hT hh hδ hβ ha hw h.localized)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
