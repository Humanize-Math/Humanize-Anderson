import Critical.TransitArcGreenVacant
import Critical.SpatialRestartProportion
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenWidthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenWidthSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenWidthBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => M*Real.log N
local notation "T₀" => (2*(|M*Real.log N|+1))^4



open Shot
local notation "ind" => level s N θ


variable {e r : ℕ}


local notation "ε₀" => Real.exp (-16*A)
local notation "u₀" => (historyExponent m+61)
local notation "hop" => (4*(r+2)+3)


include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem next_width (g : Regime C N θ) (hj : j < endIndex)
    (hl : l ∈ between s N θ j) (hk : k ≤ j+1) :
    A^2*(256*(A^2*rad k)) ≤ A^25*(sensorRadius s l/4) := by
  have ha := s.pos
  have ht := d.fit.pos hj.le
  have hn := g.ready.large
  have hp := zero_le_one.trans hn
  have hb : 1024*(N^θ)^2 ≤ A := by
    have h₀' : 1024 ≤ (N^θ)^2 := (show (1024:ℝ) = 32^2 by norm_num).le.trans
        (pow_le_pow_left₀ (by norm_num) g.low 2)
    refine (mul_le_mul_of_nonneg_right h₀' (sq_nonneg (N^θ))).trans ?_
    rw [←pow_add,←Real.rpow_mul_natCast hp]
    exact (Real.rpow_le_rpow_of_exponent_le hn
      (show θ*((2+2:ℕ):ℝ) ≤ 1 by norm_num;linarith only [g.short])).trans
        ((Real.rpow_one N).le.trans d.fit.low)
  have he : 1024*rad k ≤ A*Real.sqrt (s.grid.t (l+1)) := by
    refine (mul_le_mul_of_nonneg_left ((d.fit.site_le g hk hj).trans
      ((div_le_iff₀ ht).mp (g.bounds d.fit hj).2.2)) (by norm_num : (0:ℝ) ≤ 1024)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul hb (d.slot_radius_edge g hj hl le_rfl) ht.le ha.le
  unfold sensorRadius
  rw [show A^25*(Real.sqrt (s.grid.t (l+1))/A^20/4) =
      A^2*((A/4)*(A^2*Real.sqrt (s.grid.t (l+1)))) by field_simp; ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg A)]

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem expanded_small (hk : k ≤ endIndex) (hu : A^2*Real.exp (-A/100) ≤ 1/4) :
    (A^2+1)*Real.sqrt (s.grid.t (ind k+1)) ≤ 1 := by
  have hr := d.fit.pos hk
  have hb := (Real.log_le_iff_le_exp hr).mp (d.radius_upper hk)
  have he : Real.sqrt (s.grid.t (ind k+1)) ≤ 2*rad k :=
    Real.sqrt_le_iff.mpr ⟨by positivity, (d.restart_front hk).2.trans
      (by nlinarith only [sq_nonneg (rad k)])⟩
  have h₁ : 1 ≤ A^2 := one_le_pow₀ (d.fit.positive.le.trans d.fit.low)
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (by
    linarith only [mul_le_mul_of_nonneg_right h₁ hr.le,
      mul_le_mul_of_nonneg_left hb (sq_nonneg A),hu])

end Board
end Gauge
end Critical.Shield.Method.Vary
