import Critical.TransitArcGreenRate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenDiscountFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}

/-- Conditional pressure estimate at one old radius. The probability
estimate need only hold after testing on the raw information of one ball. -/
def LocalPressure (hj : j < endIndex) (κ ρ c : ℝ) (D : ℕ) : Prop :=
  ∀ y : UnitTorus, ∀ S : Set (ℕ → Ω),
    MeasurableSet[(rawInfo W (Metric.closedBall y ρ)).space] S →
    ∀ x : UnitTorus, (ν₀).real (d.excessive hj κ x ∩ S) ≤
      Real.exp (-greenRate D A*A)/4 * (ν₀).real S + Real.exp (-(256*(c+2))*A)/4

theorem green_discount (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hχ : 0 < χ) (D : ℕ) :
    ∀ᶠ A in atTop, ∀ {N θ M : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M) {j : ℕ} (hj : j < Tangent.Radii.count N A θ)
      {κ ρ u H c : ℝ}, d.DecisionSignals →
      (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
      d.room.self_of_nhds.FrozenCells (level s N θ (j+1)) χ u → 256*(c+2)+1 ≤ u →
      (∀ l < level s N θ (j+1), s.grid.t (level s N θ (j+1)) ≤ A^1*s.grid.t (l+1) →
        max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1))) →
      d.LocalPressure hj κ ρ c D → 0 ≤ H → ∀ p : PT, ∀ Y : (ℕ → Ω) → ℂ,
      GreenPieces W (d.pointLaw (j+1)) ρ Y (A^D*H) (Real.exp (c*A)*H) ((A^36)⁻¹*H) →
      Capped ((d.pointLaw (j+1)).restrict (d.greenFailure hj κ p)) 128 Y ((A^32)⁻¹*H) := by
  filter_upwards [green_window_price q hχ D,green_fee D] with A hv hf
  intro N θ M w s d j hj κ ρ u H c hs ht hc hu hr hP hH p Y hY
  obtain ⟨hl,he⟩ := hv ((Nat.cast_le.mpr
    (d.restart_level_open (k:=j+1) hj).le).trans s.grid.count)
  have he' := he hu
  refine hY.restrict (κ:=greenRate D A) (A:=A) (H:=256*(c+2)) Measure.restrict_le_self
    (d.greenFailure_meas hj κ p) ?_ ?_
  · intro y S hS
    refine (d.conditional_green_event hs hj ht hc hr p y hS (hP y S hS)).trans ?_
    unfold greenVolume at hl he'
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg) ?_
    · linarith only [hl]
    linarith only [he']
  refine (le_mul_of_one_le_left ?_ (by norm_num : (1:ℝ) ≤ 7^4)).trans (hf hH)
  have ha := s.pos
  unfold Even.fee
  positivity

end Board
end Gauge
end Critical.Shield.Method.Vary
