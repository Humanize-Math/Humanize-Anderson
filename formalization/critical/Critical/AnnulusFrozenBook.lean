import Critical.AnnulusFrozenIterate
import Critical.AnnulusFrozenAbsorb
import Critical.AnnulusBallSpread
import Critical.AnnulusFrozenLedger
import Critical.AnnulusEvenCell
import Critical.AnnulusHeatCondition

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenBookFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance annulusFrozenBookSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenBookBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)
local notation "tariff" => amount A θ D j



/-- The gain estimate is numerical and simultaneous in every direction. -/
def Margin (A θ : ℝ) (D v : ℕ) :=
  ∀ {H σ : ℝ}, 0 ≤ H → 0 ≤ σ → σ ≤ Real.exp (13*A)*H →
    (∀ L : ℝ, σ*A^(overhead θ D)*Real.exp (L*A) ≤ Real.exp ((L+14)*A)*H) ∧
    σ*A^(overhead θ D)*Real.exp (-15*A)+σ*A^(overhead θ D)*Real.exp (-15*A)
      ≤ (A^(36+v))⁻¹*H

theorem eventual_margin (θ : ℝ) (D v : ℕ) :
    ∀ᶠ A : ℝ in atTop, Price A D 15 ∧ Margin A θ D v :=
  (eventual_price D 15).and (Even.Pieces.absorb (overhead θ D) v)

variable {e : ℕ}

theorem paid_entry (h : d.Register J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.Restarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : Margin A θ D v)
    (hh : 0 ≤ H) (hs : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^e * H)
    {Y Z : (ℕ → Ω) → ℝ}
    (hz : d.NextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z)
    (hy : ∀ᵐ z ∂ν₀, ‖Y z‖ ≤ (σ₀)*‖Z z‖) :
    PiecesAt s l (overhead θ D + e) v (L+14) H Y := by
  have hp := (Shot.factor_pos A (r₀) w.2.1.2.1 X).le
  exact (d.terminal_price h b hz).paid hp s.pos.le ha (hm hh hp hs) hy

end Board
end Gauge
end Critical.Shield.Method.Vary
