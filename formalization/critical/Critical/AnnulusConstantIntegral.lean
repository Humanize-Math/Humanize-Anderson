import Critical.AnnulusConstantEnergy

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularConstantIntegralBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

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

namespace Room

variable (h : s.Room w)
local instance annularConstantIntegralSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularConstantIntegralBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local
open Shot (constantDirection)
open scoped ScoreNoise



theorem constantDirection_norm (n : ℕ) : ‖constantDirection n‖ = 1 := by
  rw [constantDirection,oneSlot_norm,unit_probe]
  have hi := torusConstantNoiseTest_inner_self (L:=1)
  rw [real_inner_self_eq_norm_sq] at hi
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])

theorem uniform_bound (n : ℕ) (hj : j ≤ s.grid.k) (z : ℕ → Ω) :
    ‖h.uniformRate n j z‖ ≤ (motionBudget s:ℝ)*‖h.combined (coord (n+1)) j‖ := by
  refine ((h.jointRate (coord (n+1)) j z).le_opNorm _).trans ?_
  rw [constantDirection_norm,mul_one]
  exact h.jointRate_bound _ hj _

theorem uniform_meas (n : ℕ) (hj : j ≤ s.grid.k) (x : UnitTorusL2) :
    Measurable (fun z => h.uniformRate n j z x) := by
  simp only [uniformRate,jointRate,dif_pos hj]
  exact ((h.jointInput (coord (n+1)) hj).measured_rate _ _).measurable

end Room
namespace Shot
open Channel
open scoped ScoreNoise
variable (p : s.Shot y) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "j₀" => s.grid.firstFace y

theorem tested_bound (U : (ℕ → Ω) → UnitTorusOperator) (z : ℕ → Ω) :
    |p.tested h U z| ≤ ‖U z‖*‖(a₀).response z‖^2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [pow_two,← mul_assoc,mul_comm (‖U z‖ * ‖(a₀).response z‖)]
  exact mul_le_mul_of_nonneg_left ((U z).le_opNorm _) (norm_nonneg _)

theorem tested_meas (U : (ℕ → Ω) → UnitTorusOperator)
    (hu : ∀ x, Measurable (fun z => U z x)) :
    Measurable (p.tested h U) := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  letI : SecondCountableTopology UnitTorusL2 := inferInstance
  have hm : Measurable (Function.uncurry (fun x z => U z x)) :=
    measurable_uncurry_of_continuous_of_measurable (fun z => (U z).continuous) hu
  have hc : Continuous (fun t : UnitTorusL2 × UnitTorusL2 => (⟪t.1,t.2⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
  exact hc.measurable.comp ((a₀).response_meas.prodMk
    (hm.comp ((a₀).response_meas.prodMk measurable_id)))

theorem uniform_integrable (hs : (a₀).S ≤ 1) :
    Integrable (p.tested h (h.uniformRate j₀ j₀)) ν₀ := by
  let K := (Room.motionBudget s:ℝ)*‖h.combined (coord ((j₀)+1)) j₀‖
  refine (((a₀).response_square_integrable (ν₀) hs).const_mul K).mono'
    (p.tested_meas h _ (h.uniform_meas j₀ p.bound)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact (p.tested_bound h _ z).trans (mul_le_mul_of_nonneg_right
    (h.uniform_bound j₀ p.bound z) (sq_nonneg _))

end Shot
end Gauge
end Critical.Shield.Method.Vary
