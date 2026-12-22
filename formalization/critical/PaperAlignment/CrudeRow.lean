import Critical.AnnulusEvenHigh
import Critical.AnnulusFreeCrudeSandwich
import Critical.TangentDuoCrudeStart
import Critical.TransitPointBlock

/-! The physical unsmoothed variation with all earlier noise motions,
at every point of the insertion arcs, on either side of each change. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeRowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- The parameter derivative is a forward potential. The accumulated
noise response is expressed in backward potential coordinates. -/
def runningRow (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    (ht : t ∈ s.grid.arc j) (z : ℕ → Ω) : Op :=
  let v := forward (r₀) w.2.1.2.1 X
  Shot.sandwich ((h₀).contact hj ht) z v.2.1
    ((h₀).tangentJet j z v - d.U hk X j z)

theorem runningRow_block (hk : k ≤ endIndex) (X : TangentV) (r : s.Shot t) (z : ℕ → Ω) :
    d.runningRow hk X r.bound r.arc z =
      r.blockRow (h₀) (r₀) X (d.U hk X (s.grid.firstFace t)) z := by
  let v := forward (r₀) w.2.1.2.1 X
  let b := (h₀).contact r.bound r.arc
  let D := (h₀).tangentJet (s.grid.firstFace t) z v
  let U := d.U hk X (s.grid.firstFace t) z
  change Shot.sandwich b z v.2.1 (D-U) = Shot.sandwich b z v.2.1 D +
    (((b.base^2)⁻¹:ℝ):ℂ) • (b.G z * (U * b.G z))
  rw [Shot.sandwich,Shot.sandwich,sub_mul,←add_sub_assoc,mul_sub,smul_sub,
    Complex.ofReal_neg,neg_smul,neg_smul,sub_neg_eq_add]

/-- Divide the first variation of the inverse by the square of the radius. -/
def rawDerivative (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    (ht : t ∈ s.grid.arc j) (z : ℕ → Ω) : Op :=
  let a := (h₀).contact hj ht
  let v := forward (r₀) w.2.1.2.1 X
  let T := (h₀).tangentJet j z v - d.U hk X j z
  ((-a.S⁻¹:ℝ):ℂ) • (a.G z * (Shot.insertion a z v.2.1 + T * a.G z))

theorem rawDerivative_norm (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    (ht : t ∈ s.grid.arc j) (z : ℕ → Ω) :
    ‖d.rawDerivative hk X hj ht z‖ ≤ ‖d.runningRow hk X hj ht z‖ := by
  let a := (h₀).contact hj ht
  have ha := a.positive
  have hs : a.S ≤ 1 := (h₀).observation_time hj ht
  have hb : a.base ≤ a.S := by
    rw [a.base_eq]
    linarith only [Real.add_one_le_exp (-a.S)]
  have he := (pow_le_pow_left₀ a.base_pos.le hb 2).trans
    (by rw [sq]; exact mul_le_of_le_one_left ha.le hs : a.S^2 ≤ a.S)
  have hr : d.rawDerivative hk X hj ht z =
      ((a.base^2/a.S:ℝ):ℂ) • d.runningRow hk X hj ht z := by
    unfold rawDerivative runningRow
    dsimp only
    rw [Shot.sandwich,smul_smul,←Complex.ofReal_mul]
    congr 2
    change -a.S⁻¹ = a.base^2/a.S * (-(a.base^2)⁻¹)
    have hp := a.base_pos
    field_simp
    ring
  rw [hr]
  refine (norm_smul_le ((a.base^2/a.S:ℝ):ℂ) (d.runningRow hk X hj ht z)).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ a.base^2/a.S)]
  exact (div_le_one ha).mpr he

def rowEntry (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    (ht : t ∈ s.grid.arc j) (x : PT) (z : ℕ → Ω) : ℂ :=
  Reading.report ((h₀).contact hj ht).positive (d.runningRow hk X hj ht z) x

theorem rowEntry_block (hk : k ≤ endIndex) (X : TangentV) (r : s.Shot t)
    (x : PT) (z : ℕ → Ω) :
    d.rowEntry hk X r.bound r.arc x z =
      r.blockEntry (h₀) (r₀) X (d.U hk X (s.grid.firstFace t)) x z := by
  rw [rowEntry,d.runningRow_block]
  rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
