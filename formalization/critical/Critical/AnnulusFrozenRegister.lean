import Critical.AnnulusFrozenSegment
import Critical.AnnulusFrozenRelayBill

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenRegisterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Even.Pieces
variable {r D : ℕ}

theorem retained_register (hr : d.Retention) (hs : d.SafeCost) (hj : j < endIndex)
    (hl : l ∈ between s N θ j) (hw : w ∈ Plate β J A) (hn : ((j+1:ℕ):ℝ) ≤ A)
    (hc : ∀ i < j+1, ∀ hi : i ≤ endIndex, d.Calibrated hi)
    (hm : |M| ≤ A) (hL : 10 ≤ L)
    (hh : 0 ≤ H) (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hf : (σ₀) ≤ Real.exp (13*A)*H) (hp : Price A D 15)
    (hd : ∀ i, j-r ≤ i → i ≤ j → (load₀).D i X ≤ A^r * H) :
    d.Register J j l (j-r) D 15 (A^(r+13)*H/(σ₀)) (Real.exp (L*A)) X := by
  have ha := s.pos
  have hu : 0 < (σ₀) := Shot.factor_pos _ _ _ _
  refine ⟨hj,hl,hw,hn,hc,hp,by positivity,
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hL ha.le),?_⟩
  intro i hi hi' t
  exact (d.retained_row hr hs hj (Nat.lt_succ_of_le hi') hh hv hf t).mono
    (div_le_div_of_nonneg_right (segment_price hm (by linarith only [s.large])
      d.fit.positive.le d.fit.low hh (hd i hi hi')) hu.le)

end Board
end Gauge
end Critical.Shield.Method.Vary
