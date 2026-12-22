import Critical.MeterTrialViews

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterTrialWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000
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

open TwoLoop.Return.Difference
open scoped ENNReal
local notation "PT" => UnitTorus × UnitTorus

theorem SensorSetup.trial_windows {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/100000000 →
    ∀ᶠ M in atTop, ∀ length : ℕ, ∀ᶠ N in atTop,
      Covered W φ m B J R N → TrialViews W φ m B J R N θ M length := by
  filter_upwards [h.trial_views hcover hB family hT hh hδ hβ hg] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨n,_,χ,_,hp⟩ := hj
  intro θ ht hθ
  let b₀ := ⌈2/θ⌉₊
  let f := 60+historyWidth (2*n*b₀)+slotOfferWidth θ n b₀+slotDepth θ n b₀
  let width := f+2+2*(4*n)
  let r := pdepth θ width + restartPower θ n b₀ width + 1
  let D := width+r+7
  exact hp r D f (by unfold f; omega) θ ht hθ
    (by unfold D width; omega) (by unfold r width; omega) (by unfold D; omega)
    (by unfold f b₀; omega) (by unfold f b₀; omega) (by unfold f b₀; omega)
    (by unfold r width b₀; omega)

end Board
end Gauge
end Critical.Shield.Method.Vary
