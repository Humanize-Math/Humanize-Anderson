import Critical.AnnulusBallBuffer
import Critical.CollarMargin
import Critical.TransitArcGreenCompact
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenBufferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Even.Pieces
variable {n D : ℕ}

open Shot.Backheat Room Alarm.OffBall.Source
local notation "pair" => ((ℕ → Ω) × (ℕ → Ω))
local notation "site₀" => d.site (j:=j)


variable {D₁ : ℝ}
open Critical.Collar.Profile (layouts)


def bufferPrice (m : Method q.setup) (φ : UnitTorusMollifier) (B : ℝ) :=
  Real.sqrt (Critical.Collar.ratio (2+1) B) * bufferFactor m φ

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem buffer_micro (s : Gauge W φ m B A) (hj : 0 < s.grid.k) (ha : bufferPrice m φ B ≤ A) :
    s.buffer ≤ A*Real.sqrt s.startTime := by
  let c := Critical.Collar.ratio (2+1) B
  have hp : 0 < c := Critical.Collar.ratio_pos (by norm_num) (s.start 0).hb
  have hc : Real.exp (-A)^2 ≤ c*(s.startTime/2) := by
    have hh := Critical.Collar.floor_ratio (by norm_num : (0:ℝ) ≤ 2+1) (s.start 0).hb
      (record s.pos (0:State)).i
    rw [record_scale] at hh
    exact hh
  have ht := s.startTime_pos
  have he : Real.exp (-A) ≤ Real.sqrt c * Real.sqrt s.startTime := by
    rw [← Real.sqrt_mul hp.le,Real.le_sqrt (Real.exp_pos _).le (by positivity)]
    exact hc.trans (mul_le_mul_of_nonneg_left (by linarith only [ht]) hp.le)
  have hf : 0 ≤ bufferFactor m φ := φ.radius_nonneg.trans (le_max_left _ _)
  refine (buffer_small s hj).trans ((mul_le_mul_of_nonneg_right he hf).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem late_buffer (s : Gauge W φ m B A) (hj : 0 < s.grid.k) (ha : bufferPrice m φ B ≤ A)
    {b : ℝ} (hb : 0 < b) (hτ : A^28*s.startTime ≤ b^2) :
    s.buffer ≤ b/A^13 ∧ s.startTime ≤ (b/A^10)^2 := by
  have hp := s.pos
  have hn : 1 ≤ A := by linarith only [s.large]
  have hs : Real.sqrt s.startTime ≤ b/A^14 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (by positivity),←pow_mul,mul_comm]
    exact hτ
  refine ⟨(buffer_micro s hj ha).trans ((mul_le_mul_of_nonneg_left hs hp.le).trans_eq ?_),?_⟩
  · rw [pow_succ A 13]; field_simp; ring
  exact (Real.sqrt_le_iff.mp (hs.trans (div_le_div_of_nonneg_left hb.le
    (by positivity) (pow_le_pow_right₀ hn (by decide : 10 ≤ 14))))).2

end Board
end Gauge
end Critical.Shield.Method.Vary
