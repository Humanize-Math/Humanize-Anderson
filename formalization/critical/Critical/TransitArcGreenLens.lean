import Critical.AnnulusBallBuffer
import Critical.CollarMargin
import Critical.TransitArcGreenCompact
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenLensFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



private theorem lens_price {b T t u : ℝ} (ha : 1 ≤ A) (hχ : 2 ≤ χ*A) (hu : 0 < u)
    (ht : b^2 ≤ 2*T) (hw : T ≤ A^24*u) (hr : t ≤ b/A^13) :
    t ≤ χ*Real.sqrt u := by
  have hp := zero_lt_one.trans_le ha
  have he : b ≤ 2*A^12*Real.sqrt u := by
    have hh : b^2 ≤ (2*A^12*Real.sqrt u)^2 := by
      rw [mul_pow,mul_pow,←pow_mul,Real.sq_sqrt hu.le]
      have h₂ : 0 ≤ A^24*u := by positivity
      have hh : (12:ℕ)*2 = 24 := rfl
      rw [hh]
      linarith only [h₂,ht,hw]
    exact le_of_sq_le_sq hh (by positivity)
  refine hr.trans ((div_le_iff₀ (by positivity)).mpr (he.trans ?_))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ
    (by positivity : 0 ≤ A^12)) (Real.sqrt_nonneg _)).trans_eq ?_
  ring

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem lens_window (hj : j ≤ endIndex) (hχ : 2 ≤ χ*A)
    (hr : max s.buffer ρ ≤ rad j/A^13) :
    ∀ l < ind j, s.grid.t (ind j) ≤ A^24*s.grid.t (l+1) →
      max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1)) := by
  intro l _ hl
  have hk := d.restart_level_open hj
  have ht : (rad j)^2 ≤ 2*s.grid.t (ind j) := by
    rw [←d.site_time hj]
    exact ((h₀).shot_after hk (s.scheduled d.fit d.small hj).arc).trans
      ((s.grid.step _ hk).2.trans (mul_le_mul_of_nonneg_right
        (by linarith only [q.setup.step,q.setup.small]) (s.grid.pos _).le))
  exact lens_price (by linarith only [s.large]) hχ (s.grid.pos _) ht hl hr

theorem buffer_pair {b u v : ℝ} (ha : 2 ≤ A) (hb : 0 < b) (hu : u ≤ b/A^13) (hv : v ≤ b/A^13) :
    u+v ≤ b/A^12 := by
  have hp : 0 < A := by linarith only [ha]
  refine (add_le_add hu hv).trans ?_
  rw [← two_mul,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ b*A^12)]

end Board
end Gauge
end Critical.Shield.Method.Vary
