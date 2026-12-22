import PaperAlignment.PowerLensFar
import PaperAlignment.PowerLensSeed
import PaperAlignment.EarlierStartPrepared
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensDistanceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option Elab.async false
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




open Shot Rings
local notation "r" => Real.exp y
local notation "j₀" => s.grid.firstFace y
local notation "H₀" => UnitTorusL2
local notation "a₀" => d.point e
variable {τ u H : ℝ} {hτ : 0 < τ}

def lensStartFactor (a : ShortPulseInitial q hτ) (u : ℝ) :=
  Real.exp (-(a.γ/2*(u-max 20000000 a.C)))

def lensStartL (a : ShortPulseInitial q hτ) (A : ℝ) (i : ℕ) :=
  1+|a.C|+q.setup.potential*A^i

def lensStartCost (a : ShortPulseInitial q hτ) (A : ℝ) (i j : ℕ) :=
  4*shortProbeConstant τ*bareCost q A i j +
    earlierStartPrice A (12*(lensStartL a A i)^2) 1 1 i j

theorem lens_start_cost_small (ha : 0 < A) (a : ShortPulseInitial q hτ)
    (hu : u ≤ max 20000000 a.C) (hH : 0 ≤ H) (i j : ℕ) :
    4*shortProbeConstant τ*H*bareCost q A i j ≤
      lensStartCost a A i j*lensStartFactor a u*H := by
  have hc := (show 0 ≤ shortProbeConstant τ from sq_nonneg _)
  have he : 1 ≤ lensStartFactor a u :=
    Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (half_pos a.pos).le (sub_nonpos.mpr hu)))
  have hb := q.beta
  have hp := q.setup.bound
  have hb' : 0 ≤ bareCost q A i j := by unfold bareCost; positivity
  rw [mul_right_comm _ H]
  apply mul_le_mul_of_nonneg_right _ hH
  unfold lensStartCost
  refine (le_add_of_nonneg_right ?_).trans (le_mul_of_one_le_right ?_ he)
  · unfold earlierStartPrice; positivity
  unfold earlierStartPrice; positivity

theorem lens_start_cost_large (ha : 0 < A) (a : ShortPulseInitial q hτ)
    (hu : 0 ≤ u) (hH : 0 ≤ H) (i j : ℕ) :
    let P₀ := 12*(lensStartL a A i)^2
    let E := Real.exp (-(a.γ*u))
    earlierStartPrice A P₀ E H i j ≤ lensStartCost a A i j*lensStartFactor a u*H := by
  intro P₀ E
  have hc := (show 0 ≤ shortProbeConstant τ from sq_nonneg _)
  have hb := q.beta
  have hp := q.setup.bound
  have hb' : 0 ≤ bareCost q A i j := by unfold bareCost; positivity
  have hP : 0 ≤ P₀ := by unfold P₀; positivity
  have hm : 0 ≤ max 20000000 a.C := by exact le_max_of_le_left (by norm_num)
  have he : 0 ≤ lensStartFactor a u := (Real.exp_pos _).le
  have h₁ : E ≤ lensStartFactor a u := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_nonneg a.pos.le hu,mul_nonneg a.pos.le hm]
  have h₂ : Real.sqrt E ≤ lensStartFactor a u := by
    rw [Real.sqrt_le_iff]
    refine ⟨he,?_⟩
    rw [lensStartFactor, sq,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_nonneg a.pos.le hm]
  have ht : earlierStartPrice A P₀ 1 1 i j ≤ lensStartCost a A i j :=
    le_add_of_nonneg_left (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht he) hH)
  unfold earlierStartPrice
  rw [Real.sqrt_one]
  refine le_trans (b := 80*H*((24*ringGain^2+2)*P₀^2*lensStartFactor a u) +
    12*P₀*lensStartFactor a u*A^(i+j+5)*H) ?_ (by exact le_of_eq (by ring))
  gcongr


end Board
end Gauge
end Critical.Shield.Method.Vary
end
