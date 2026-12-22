import Critical.AnnulusFreeApertureRates
import Critical.AnnulusFreeCompensation
import Critical.AnnulusPointBudget
import Critical.AnnulusFreeShortage

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleTowerCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularCycleTowerCostSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleTowerCostBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "π₀" => coord (endLevel+1)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem rowTest_cost (hr : d.RowBudget) (hj : j ≤ endIndex) (z : ℕ → Ω) :
    ‖d.rowTest hj z‖ ≤ Shot.speed m A := by
  let a := d.site hj
  let p := s.scheduled d.fit d.small hj
  have ha := a.positive
  have hb := a.pos
  have hs : a.S ≤ 1 := under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  have h₁ : ‖d.freeRowRate (level s N θ j) z‖ ≤ (β/2)^2 * Shot.speed m A :=
    ((h₀).jointRate_bound (π₀) p.bound z).trans (hr _ p.bound)
  have hc : 0 ≤ ‖d.freeRowRate (level s N θ j) z‖ := ContinuousLinearMap.opNorm_nonneg _
  have h₂ : ‖rowArm a z‖ ≤ (a.base^2)⁻¹ * (a.S/β)^2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro T
    change ‖(((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (T * a.G z))‖ ≤ _
    refine (norm_smul_le (((a.base^2)⁻¹:ℝ):ℂ) (a.G z * (T * a.G z))).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by positivity)
    have h₃ : ‖a.G z‖ ≤ a.S/β := (a.solve z).choose_spec.2
    exact (mul_le_mul h₃ ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h₃ (norm_nonneg T))) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ((rowArm a z).opNorm_comp_le (d.freeRowRate (level s N θ j) z)).trans
    ((mul_le_mul h₂ h₁ hc (by positivity)).trans ?_)
  rw [←mul_assoc]
  refine mul_le_of_le_one_left (show 0 ≤ Shot.speed m A from (Real.exp_pos _).le) ?_
  have h₄ := pow_le_pow_left₀ ha.le (Reading.base_lower a hs) 2
  have h₅ := a.base_pos
  field_simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg β)]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cell_abs (hr : d.RowBudget) (hj : j < endIndex)
    (t : UnitTorus) (i : C₁) (z : ℕ → Ω) :
    ‖d.cellRate hj t i z‖ ≤ Shot.readingCost (M*Real.log N) * Shot.speed m A := by
  have hs : (d.site hj.le).S ≤ 1 :=
    under ((d.radius_upper hj.le).trans (by linarith only [s.pos]))
  have he := Shot.readingCost_pos (M*Real.log N)
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg he (show 0 ≤ Shot.speed m A from (Real.exp_pos _).le)) ?_
  intro u
  let p := s.scheduled d.fit d.small hj.le
  let h := h₀
  refine (Shot.cube_cost p h hs (d.fit.pos hj.le) (M*Real.log N)
    (d.rowTest hj.le z u) (tile t i)).trans ?_
  rw [mul_assoc (Shot.readingCost _) (Shot.speed _ _)]
  exact mul_le_mul (mul_le_of_le_one_right he hs)
    ((d.rowTest hj.le z).le_of_opNorm_le (d.rowTest_cost hr hj.le z) _) (norm_nonneg _) he

end Board
end Gauge
end Critical.Shield.Method.Vary
