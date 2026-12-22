import PaperAlignment.PowerCrudeMeasRow
import PaperAlignment.CrudeCellsInput
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcNormedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ

theorem raw_measured_global (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    (ht : t ∈ s.grid.arc j) : AEStronglyMeasurable (d.rawDerivative hk X hj ht) ν₀ := by
  let a := (h₀).contact hj ht
  have he : d.rawDerivative hk X hj ht =
      fun z => ((a.base^2/a.S:ℝ):ℂ) • d.runningRow hk X hj ht z := by
    funext z
    let V := forward (r₀) w.2.1.2.1 X
    let T := (h₀).tangentJet j z V - d.U hk X j z
    let D := a.G z * (Shot.insertion a z V.2.1 + T * a.G z)
    change ((-a.S⁻¹:ℝ):ℂ) • D =
      ((a.base^2/a.S:ℝ):ℂ) • (((-(a.base^2)⁻¹:ℝ):ℂ) • D)
    have hb := a.base_pos
    rw [smul_smul,←Complex.ofReal_mul,show a.base^2/a.S * (-(a.base^2)⁻¹) = -a.S⁻¹ by
      rw [mul_neg,div_mul_eq_mul_div,mul_inv_cancel₀ (by positivity),one_div]]
  rw [he]
  exact (d.running_measured_global hk X hj ht).const_smul ((a.base^2/a.S:ℝ):ℂ)

def AnyRadius (X : TangentV) (p : ℕ) (D : ℝ) : Prop :=
  ∀ {k} (hk : k ≤ endIndex) {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
    Bound ν₀ p (d.rawDerivative hk X hj ht) D ∧
    ∀ x, Bound ν₀ p (d.rowEntry hk X hj ht x) D

theorem any_radius (h : d.AllRadii X p H) {D : ℝ} (hd : H ≤ D) : d.AnyRadius X p D := by
  intro k hk j hj t ht
  have hh := h hk hj ht
  exact ⟨(hh.1.bound (d.raw_measured_global hk X hj ht)).mono hd,
    fun x => ((hh.2 x).bound (d.rowEntry_measured_global hk X hj ht x)).mono hd⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem crude_interior (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j)
    (he : t ≤ -Critical.Budget.a*A) : j < s.grid.k := by
  refine lt_of_le_of_ne hj fun h => ?_
  have hu := ht.1
  rw [h,show s.grid.logPoint s.grid.k = -β*A from final_radius (s.sample 0)] at hu
  unfold Critical.Budget.a at he
  linarith only [s.pos,mul_le_mul_of_nonneg_right d.small s.pos.le,he,hu]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
