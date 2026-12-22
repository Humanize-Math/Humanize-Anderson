import PaperAlignment.CommonPhiDelayedColumn

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorDelayedEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open scoped ENNReal

/-- Scalar observables on one physical inverse column. -/
def energyColumn (t : ℝ) (x D : UnitTorusL2) (R : UnitTorusOperator) : ℝ :=
  t * (⟪R D - x,D⟫_ℂ).re

def sizeColumn (D : UnitTorusL2) (R : UnitTorusOperator) : ℝ := ‖R D‖^2

def inverseAt (hj : j < a.grid.k) (z : ℕ → Ω) : UnitTorusOperator :=
  (h.preFace hj).resolved (restore W z)

theorem inverseAt_strong :
    StronglyMeasurable (h.inverseAt hj) :=
  ((h.preFace hj).strong (h.allowed.phiStrongPre hₐ j)).comp_measurable (restore_measurable W)

theorem inverseAt_bound (z : ℕ → Ω) : ‖h.inverseAt hj z‖ ≤ (τ)/(δ₀) := by
  unfold inverseAt
  rw [← h.medium_readout hj]
  exact (h.medium (restore W z) j hj).R_norm (mul_pos (by norm_num) q.setup.pos)

theorem energy_measurable (x D : UnitTorusL2) :
    Measurable (energyColumn (τ) x D ∘ h.inverseAt hj) := by
  have hr : Continuous (fun R : UnitTorusOperator => R D - x) :=
    (continuous_id.clm_apply continuous_const).sub continuous_const
  have he : Continuous (energyColumn (τ) x D) :=
    continuous_const.mul (Complex.continuous_re.comp (hr.inner continuous_const))
  exact (he.comp_stronglyMeasurable (h.inverseAt_strong hj)).measurable

theorem size_measurable (D : UnitTorusL2) :
    Measurable (sizeColumn D ∘ h.inverseAt hj) := by
  have hr : Continuous (fun R : UnitTorusOperator => R D) := continuous_id.clm_apply continuous_const
  have he : Continuous (sizeColumn D) := hr.norm.pow 2
  exact (he.comp_stronglyMeasurable (h.inverseAt_strong hj)).measurable

/-- Finiteness of every moment, including the mean used to center each
scalar, without stopping the physical construction at a bad sample. -/
theorem inverseAt_moments (x D : UnitTorusL2) (p : ℝ≥0∞) :
    MemLp (energyColumn (τ) x D ∘ h.inverseAt hj) p (P₀) ∧
    MemLp (sizeColumn D ∘ h.inverseAt hj) p (P₀) := by
  have hi (z : ℕ → Ω) : ‖h.inverseAt hj z D‖ ≤ (τ)/(δ₀) * ‖D‖ :=
    ((h.inverseAt hj z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h.inverseAt_bound hj z) (norm_nonneg _))
  constructor
  · refine MemLp.of_bound (h.energy_measurable hj x D).aestronglyMeasurable
      (|(τ)| * (((τ)/(δ₀) * ‖D‖ + ‖x‖) * ‖D‖)) (.of_forall fun z => ?_)
    rw [Function.comp_apply,energyColumn,Real.norm_eq_abs,abs_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans ?_)) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add_right (hi z) _)) (norm_nonneg _)
  · refine MemLp.of_bound (h.size_measurable hj D).aestronglyMeasurable
      (((τ)/(δ₀)*‖D‖)^2) (.of_forall fun z => ?_)
    rw [Function.comp_apply,sizeColumn,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hi z) 2

end PhiPlane
end Critical.Shield.Prescribed
