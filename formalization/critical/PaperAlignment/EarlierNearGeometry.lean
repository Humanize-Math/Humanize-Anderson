import PaperAlignment.EarlierNearWidth

/-! Scale comparisons for the motion dependence window. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem earlier_window_before (hj : j < endIndex)
    (hu : 4*(16*|M|+2) ≤ N^(θ/2)) :
    motionWindow M N θ * rad j ≤ rad (j+1) := by
  have hn := zero_lt_one.trans d.fit.positive
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (d.fit.pos hj.le).le)
    ((le_div_iff₀ (d.fit.pos hj.le)).mp (d.fit.ratio hj).1)
  have he : N^θ = N^(θ/2)*N^(θ/2) := by
    rw [←Real.rpow_add hn,add_halves]
  rw [he,motionWindow]
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ N^(θ/2))]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem earlier_window_next (hj : j < endIndex)
    (hu : 4*(16*|M|+2) ≤ N^(θ/2)) (hs : rad (j+1) ≤ obsR) (hm : 2 ≤ m₀) :
    m₀/2*obsR + motionWindow M N θ * rad j ≤ m₀*obsR := by
  linarith only [d.earlier_window_before hj hu,hs,mul_le_mul_of_nonneg_right hm (Real.exp_pos y).le]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem earlier_window_inside (hs : rad j ≤ obsR) (hm : 0 ≤ m₀) :
    m₀*obsR ≤ (m₀+motionWindow M N θ)*obsR ∧
    m₀/2*obsR + motionWindow M N θ * rad j ≤ (m₀+motionWindow M N θ)*obsR := by
  have hn := zero_lt_one.trans d.fit.positive
  have hp : 0 ≤ motionWindow M N θ := by unfold motionWindow; positivity
  rw [add_mul]
  exact ⟨le_add_of_nonneg_right (by positivity),
    add_le_add (by linarith only [mul_nonneg hm (Real.exp_pos y).le]) (mul_le_mul_of_nonneg_left hs hp)⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem earlier_initial_padding (hw : w ∈ Plate β J A) (hn : 2*φ.radius ≤ N^(1/100:ℝ))
    (hs : (r₀) ≤ obsR) : (h₀).data.i.ε * φ.radius ≤ obsR := by
  rw [show (h₀).data.i.ε = Real.exp (-(-w.1)) from record_scale (h₀).pos w.2.1]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hw.1)) φ.radius_nonneg).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hn (Real.exp_pos (-A)).le,d.fit.first.1,hs]

end Board
end Gauge
end Critical.Shield.Method.Vary