import Critical.AnnulusBallTrial
import Critical.TransitHeatBoard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallRestartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

variable {i l : ℕ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slope_matrix (w : Input) (A r : ℝ) (X : TangentV) :
    scaling w A r X * ‖kinetic (passing w A r X).2.1‖ = ‖X.2.2.2‖ := by
  let c := scaling w A r X
  have hc : 0 < c := Shot.factor_pos A r w.2.1.2.1 X
  change c * ‖-(c⁻¹) • X.2.2.2‖ = _
  rw [_root_.norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
    ←mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]

def recent (hk : k ≤ endIndex) (X : TangentV) (i l : ℕ) (z : ℕ → Ω) (x : UnitTorus) :=
  scaling w A (r₀) X * ‖(h₀).vectorRate l z 0
    ((d.motion hk X).response l z -
      (d.motion ((pause_le s N θ k i).trans hk) X).response l z) x‖

theorem pause_sensor (hk : k ≤ endIndex) (hl : l < s.grid.k) (i : ℕ)
    (z : ℕ → Ω) (x : UnitTorus) :
    d.sensor (X:=X) hk l z x ≤
      (σ₀)*‖(h₀).vectorRate l z (v₀) (d.beforeFace hk X i z l) x‖ +
      d.recent hk X i l z x := by
  let V := (h₀).jet (v₀) s.surface l z
  let R := (d.motion hk X).response l z
  let U := (d.motion ((pause_le s N θ k i).trans hk) X).response l z
  have hc : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have he : (h₀).vectorRate l z (v₀) (V+R) x = (h₀).vectorRate l z (v₀) (V+U) x +
      (h₀).vectorRate l z 0 (R-U) x := by
    rw [show V+R = V+U + (R-U) by abel]
    exact funext fun _ => (h₀).slope_add hl z (v₀) (V+U) (R-U) _ _
  change (σ₀)*‖(h₀).vectorRate l z (v₀) (V+R) x‖ ≤ (σ₀)*_ + (σ₀)*_
  rw [he,←mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hc.le

def earlyOperator (hk : k ≤ endIndex) (X : TangentV) (hi : i < s.grid.k) (z : ℕ → Ω) :=
  Shot.sandwich ((h₀).faceContact hi) z (passing w A (r₀) X).2.1 (d.beforeFace hk X i z i)

def area (s : Gauge W φ m B A) (l i : ℕ) (T : Op) (x : UnitTorus) :=
  s.grid.t (l+1) * Real.sqrt (localEnergy (Shot.warm_pos (s.grid.pos (i+1))) T x
    (24*(A^2*Real.sqrt (s.grid.t (l+1)))))

def prePrice (hk : k ≤ endIndex) (X : TangentV) (l : ℕ)
    (hi : i < s.grid.k) (η Z : ℝ) (z : ℕ → Ω) (x : UnitTorus) :=
  let T := d.earlyOperator hk X hi z
  scaling w A (r₀) X * (area s l i T x + Real.exp (-η*A)*(‖T‖+2*Z))

end Board
end Gauge
end Critical.Shield.Method.Vary

