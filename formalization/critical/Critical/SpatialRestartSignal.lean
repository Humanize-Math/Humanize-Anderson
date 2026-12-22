import Critical.SpatialRestartHistory
import Critical.SpatialRestartExclusion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartSignalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartSignalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartSignalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

open Alarm.Selection

def SensorIdentity (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w) {j : ℕ}, j ≤ s.grid.k →
    h.AgreesAt j ∧ h.frozenSafe j = h.safe j ∧
    ∀ z, h.frozenNoise (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) j z =
      h.jointRate (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) j z

def HeatedPlates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (ζ₀ : Spatial.Deep.Depth) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η C : ℝ}, 0 < η → 0 ≤ C →
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
      {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      w ∈ Plate β J A → t ≤ -A/100 → Through (s.rolling (-w.1) w.2.1) P t R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(8*ζ₀.val)*A) ∧
        ∀ z ∉ E, HeatCharge (hw.self_of_nhds.contact hj ht) z s.startTime A (Real.exp (η*A)) C

def restartPrice (m : Method q.setup) (K : ℝ) :=
  1024*(frozenExponent q m.H K+64)

theorem restartPrice_lower (m : Method q.setup) (K : ℝ) :
    256*(historyExponent m+63) ≤ restartPrice m K := by
  unfold restartPrice
  rw [frozenExponent_eq]
  linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le, historyExponent_nonneg m]

theorem restartPrice_nonneg (m : Method q.setup) (K : ℝ) : 0 ≤ restartPrice m K :=
  le_trans (by linarith only [historyExponent_nonneg m]) (restartPrice_lower m K)

def RestartCover (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ) : Prop :=
  OffBall.Clipping W φ (restartPrice m K+2) (B/2) ∧
    Screens W φ m 2 B (restartPrice m K+13)

end Board
end Gauge
end Critical.Shield.Method.Vary
