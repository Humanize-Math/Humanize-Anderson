import PaperAlignment.AmplitudePoint
import PaperAlignment.AmplitudeBoard

/-! Terminal scalar equations displayed on the measured modes and the actual
covariance row. The charge is that of the same selected sum of motions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Critical.Amplitude (axisRead scalarLine threeRows LastAxis)

open TwoLoop.Return.Difference
namespace Gauge.Board
variable (b₀ : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ
local notation "V₀" => Tangent.Match.Velocity MatrixData


variable [StandardBorelSpace Ω] [Nonempty Ω]
open Amplitude (scalarPath varianceSpeed)
variable {c Q u₀ E : ℝ} {a₀ v : State}


def LastReadings (X : V₀) (C : ℝ) : Prop :=
  let g := w.2.1.2.1
  let k := endIndex
  let r := Real.exp (-A/100)
  let p := s.scheduled b₀.fit b₀.small (le_refl k)
  r ^ 2 * b₀.meanField k X 0 = 0 ∧
  (b₀.meanField k X 0 - b₀.meanField k X (axis 0)) / unit = 0 ∧
  p.varianceRow b₀.room.self_of_nhds b₀.room (rad 0) X = 0 ∧
  b₀.charge (le_refl k) X ≤ 4*(1+C)*(g*N^(-1/50:ℝ))*(rad 0/r)^(1/4:ℝ)

variable {b₀}

theorem FourDirection.terminal (h : b₀.FourDirection C E L c Q d a₀ u₀ v) :
    ∃ (a b : ℝ) (ρ : State),
      let X := Tangent.Match.trial a b w.2.1.2.1 (1,ρ)
      v = reverseVelocity (rad 0) w.2.1.2.1 X ∧
      b₀.LastReadings X C ∧
      ∀ j ≤ endIndex, b₀.physicalReadings.D j X ≤
        4*(1+C)*(w.2.1.2.1*N^(-1/50:ℝ))*(rad 0/rad j)^(1/4:ℝ) := by
  obtain ⟨a,b,ρ,_,hv,hz,_,_,_,hD⟩ := h.2.1
  let X := Tangent.Match.trial a b w.2.1.2.1 (1,ρ)
  let T := b₀.physicalReadings
  change (T.m endIndex X,T.b endIndex X,axisRead (T.z endIndex X) • scalarLine) = 0 at hz
  simp only [Prod.mk_eq_zero] at hz
  have hz' : axisRead (T.z endIndex X) = 0 := by
    have hn := congrArg norm hz.2.2
    rwa [Amplitude.scalar_norm,norm_zero,abs_eq_zero] at hn
  have hr : rad endIndex = Real.exp (-A/100) := if_neg (lt_irrefl _)
  have hc := hD endIndex le_rfl
  change T.D endIndex X ≤ _ at hc
  change b₀.physicalReadings.D endIndex X ≤ _ at hc
  rw [b₀.reading_charge _ le_rfl,hr] at hc
  refine ⟨a,b,ρ,hv,⟨?_,?_,?_,hc⟩,hD⟩
  · rw [← hr,← b₀.reading_mass _ le_rfl]
    exact hz.1
  · rw [← b₀.axis_scalar_reading _ _ le_rfl]
    exact hz'
  · rw [← s.measure_variance b₀.fit b₀.small b₀.room (b₀.price b₀.cumulant b₀.fourth) le_rfl]
    exact hz.2.1

#print axioms FourDirection.terminal
end Gauge.Board
end Critical.Shield.Method.Vary
