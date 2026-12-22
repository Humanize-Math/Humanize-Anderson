import Critical.SpatialRestartGreenWeight
import Critical.JointCellWeight
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenVolumeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Alarm.OffBall.Source Tangent.Even
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod (μ₀) (μ₀))
variable {w : ℝ} (hw : 0 < w) (ψ : Fn)

def density (w : ℝ) (ψ : Fn) (p : PT) :=
  Shot.Thermal.fee 0 ψ p * Arc.weight w p.1 p.2 ^ 2

theorem density_nn (p : PT) : 0 ≤ density w ψ p :=
  mul_nonneg (fee_nn _ _ _) (sq_nonneg _)

include hw in
theorem density_cont : Continuous (density w ψ) :=
  (fee_cont 0 ψ).mul ((Arc.weight_cont hw).pow 2)

def weightedLaw (w : ℝ) (ψ : Fn) := (ν₂).withDensity (fun p => ENNReal.ofReal (density w ψ p))

include hw in
theorem weighted_finite : IsFiniteMeasure (weightedLaw w ψ) :=
  isFiniteMeasure_withDensity_ofReal ((density_cont hw ψ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral

include hw in
theorem weighted_eq (F : PT → ℝ) :
    (∫ p, F p ∂weightedLaw w ψ) = ∫ p, density w ψ p * F p ∂ν₂ := by
  rw [weightedLaw,integral_withDensity_eq_integral_toReal_smul (density_cont hw ψ).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (density_nn _ _)]

include hw in
theorem weighted_mass (hc : Arc.Convolution w C) :
    (weightedLaw w ψ).real univ ≤ C*w^4 * Shot.Thermal.mass ψ := by
  have he := weighted_eq hw ψ (fun _ => 1)
  simp only [integral_const,smul_eq_mul,mul_one] at he
  have hi := (density_cont hw ψ).integrable_of_hasCompactSupport (μ:=ν₂)
    (HasCompactSupport.of_compactSpace _)
  have hh : Integrable (fun y => Real.exp (ψ y)^2) (μ₀) :=
    ((ψ.continuous.rexp).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [he,integral_prod_symm _ hi,Shot.Thermal.mass,← integral_const_mul]
  refine integral_mono hi.integral_prod_right (hh.const_mul _) ?_
  intro y
  dsimp only
  have hs : Arc.weight w y y = 1 := by
    simp [Arc.weight,physicalNonlinearWeight]
  have h₁ (x : UnitTorus) : Arc.weight w x y^2 = Arc.weight w y x * Arc.weight w x y := by
    rw [sq]
    unfold Arc.weight
    rw [dist_comm y x]
  simp only [density,Shot.Thermal.fee,ContinuousMap.zero_apply,Real.exp_zero,one_pow,one_mul,h₁,
    integral_const_mul]
  have hm := hc y y
  rw [hs,mul_one] at hm
  exact (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq (mul_comm _ _)

end Critical.Shield.Method.Vary.Gauge.Board.Green
