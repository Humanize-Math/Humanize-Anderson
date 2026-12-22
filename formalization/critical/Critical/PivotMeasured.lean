import Critical.PivotRows
import Critical.PivotSchedule

/-! A concrete family of twelve signed readings on the block mesh.
Only the three upper bounds for the point variation, cubic cumulant
and unprojected mean are left free. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotMeasuredInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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


namespace Gauge
structure Bounds where
  D : ℕ → Velocity MatrixData → ℝ
  U : ℕ → Velocity MatrixData → ℝ
  F : ℕ → Velocity MatrixData → ℝ

variable (s : Gauge W φ m B A) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (b : Bounds)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "firstSize" => Tangent.Radii.radius N A θ 0

def measurements : Readings MatrixData where
  m i := (s.scheduled p hu (min_le_right i (endIndex))).massRow hw.self_of_nhds hw (firstSize)
  b i := (s.scheduled p hu (min_le_right i (endIndex))).varianceRow hw.self_of_nhds hw (firstSize)
  z i := (s.scheduled p hu (min_le_right i (endIndex))).kineticRow hw.self_of_nhds hw (firstSize)
  D := b.D
  U := b.U
  F := b.F

theorem measure_mass (hj : j ≤ endIndex) (x : Velocity MatrixData) :
    (s.measurements p hu hw b).m j x = Tangent.Radii.radius N A θ j ^ 2 *
      (s.scheduled p hu hj).spectrum hw.self_of_nhds hw (firstSize) x 0 := by
  simp only [measurements,min_eq_left hj]
  rw [Shot.massRow_eq]
  change Real.exp (-(-Real.log (Tangent.Radii.radius N A θ j))) ^ 2 * _ = _
  rw [neg_neg,Real.exp_log (p.pos hj)]

theorem measure_variance (hj : j ≤ endIndex) (x : Velocity MatrixData) :
    (s.measurements p hu hw b).b j x =
      (s.scheduled p hu hj).varianceRow hw.self_of_nhds hw (firstSize) x := by
  simp only [measurements,min_eq_left hj]

theorem measure_matrix (hj : j ≤ endIndex) (x : Velocity MatrixData) :
    (s.measurements p hu hw b).z j x = Tangent.Match.project
      ((s.scheduled p hu hj).spectrum hw.self_of_nhds hw (firstSize) x) := by
  simp only [measurements,min_eq_left hj]
  rfl

theorem vanish (x : Velocity MatrixData) :
    let P := s.scheduled p hu (le_refl (endIndex))
    let F := P.spectrum hw.self_of_nhds hw (firstSize) x
    (s.measurements p hu hw b).matrix (endIndex) x = 0 ↔
      F 0 = 0 ∧ P.varianceRow hw.self_of_nhds hw (firstSize) x = 0 ∧
        Tangent.Match.project F = 0 := by
  intro P F
  change ((s.measurements p hu hw b).m (endIndex) x, (s.measurements p hu hw b).b (endIndex) x,
    (s.measurements p hu hw b).z (endIndex) x) = 0 ↔ _
  simp only [Prod.mk_eq_zero,
    s.measure_mass p hu hw b le_rfl,s.measure_variance p hu hw b le_rfl,
    s.measure_matrix p hu hw b le_rfl,mul_eq_zero,(sq_pos_of_pos (p.pos le_rfl)).ne',
    false_or]
  rfl

end Gauge
end Critical.Shield.Method.Vary
