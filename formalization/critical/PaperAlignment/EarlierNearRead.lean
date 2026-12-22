import PaperAlignment.EarlierNear
import PaperAlignment.EarlierNearSum

/-! True annular motion as a jump for the integrated direction at the current face. -/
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

def annularVelocity (hj : j < endIndex) (X : TangentV) (z : ℕ → Ω) :=
  ∫ t, d.stepDirection hj X z t

theorem motion_entry (hj : j < endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ b : PT,
    Reading.report (obsA).positive (d.pointMotion e j X z) b =
      Reading.jump (obsA) z ((h₀).jointRate (coord (last+1)) (obs) z
        (d.annularVelocity hj X z)) b := by
  filter_upwards [d.point_step e hj X,d.increment hj X] with z hz hi b
  rw [←hz,d.earlier_point_difference e hj X z,hi (obs),Reading.report_pulse,Reading.jump]
  let a := (obsA)
  let T := d.freeRowRate (obs) z (d.annularVelocity hj X z)
  change ((a.S^3:ℝ):ℂ) * ⟪Reading.pulse a b.1,
      ((((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (T * a.G z))) (Reading.pulse a b.2)⟫_ℂ =
    ((a.S^3 / a.base^2:ℝ):ℂ) * ⟪a.G z (Reading.pulse a b.1),T (a.G z (Reading.pulse a b.2))⟫_ℂ
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    inner_smul_right,← Shot.green_symm,Complex.ofReal_div,Complex.ofReal_inv]
  ring

variable {κ G Y : ℝ} {μ : Measure (ℕ → Ω)}

theorem motion_separation (hj : j < endIndex) (X : TangentV) (hp : p ≠ 0)
    (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 ≤ G) (hμ : μ ≤ ν₀)
    (hh : ∀ᵐ z ∂μ, (h₀).GlobalJump (last+1) (obs) z (obsA) κ (obsR) G ∧
      (h₀).LocalJump (last+1) (obs) z (obsA) κ (obsR) G)
    (b : Seed.Cover (obsR))
    (hb : ∀ i, Capped μ p (fun z => crudeCell b i (d.annularVelocity hj X z)) Y)
    (u : PT) :
    Capped μ p (fun z => Reading.report (obsA).positive (d.pointMotion e j X z) u)
      ((G*Real.exp (-κ*(dist u.1 u.2/obsR))) * (packing (κ/2) * Y)) := by
  refine (motion_sep hp hg (Real.exp_pos _) hu hk hh u b (d.annularVelocity hj X) hb).major ?_
  filter_upwards [ae_mono hμ (d.motion_entry e hj X)] with z hz
  exact (congrArg norm (hz u)).le

end Board
end Gauge
end Critical.Shield.Method.Vary