import Critical.TransitHeatFarL1
import Critical.AnnulusInput

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

/-- No loss of a spatial volume occurs here. The terminal input is a
bounded preimage, so only the absolute kernel integral is needed. -/
theorem local_pair {C : ℝ} (hc : 0 ≤ C) (T : UnitTorusOperator) (f : UnitTorusL2)
    (hf : ∀ᵐ u ∂μ₀, ‖f u‖ ≤ C) :
    let S := torusFourierHeat (L:=1) _ (warm_pos a.positive).le
    |(⟪T (S f),S f⟫_ℂ).re| ≤ C^2 * sizeKernel a T := by
  let ht := warm_pos a.positive
  let K := physicalHeatSmoothedKernel ht T
  have he : Integrable (fun x => ‖K x‖) ν₂ :=
    (continuous_physicalHeatSmoothedKernel ht T).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he' := (integrable_prod_iff he.aestronglyMeasurable).mp he |>.1
  dsimp only
  rw [← torusFourierHeat_inner_symmetric,sizeKernel,integral_prod _ he,← integral_const_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [L2.inner_def]
  refine norm_integral_le_of_norm_le (he.integral_prod_left.const_mul (C^2)) ?_
  filter_upwards [physicalHeatSmoothedKernel_is_integral_kernel ht T f,hf,he'] with x hx hfx hK
  refine (norm_inner_le_norm _ _).trans ?_
  rw [← hx]
  have h₀ : ‖∫ y, K (x,y) * f y ∂μ₀‖ ≤ C * ∫ y, ‖K (x,y)‖ ∂μ₀ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hK.const_mul _) ?_
    filter_upwards [hf] with y hy
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  exact (mul_le_mul h₀ hfx (norm_nonneg _)
    (mul_nonneg hc (integral_nonneg (fun _ => norm_nonneg _)))).trans_eq (by ring)

variable {T : Y → UnitTorusOperator} {μ : Measure Y} {D : ℝ}

theorem Local.bare {a : Contact Y δ} [IsFiniteMeasure μ] (h : Local a μ T D)
    (hμ : μ.real univ ≤ 1) :
    Integrable (fun z => sizeKernel a (T z)) μ ∧ (∫ z, sizeKernel a (T z) ∂μ) ≤ D := by
  have h₀ : eLpNorm (fun _ : Y => (1:ℝ)) 16 μ ≤ ENNReal.ofReal 1 := by
    rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
    simp only [enorm_one,one_mul,ENNReal.ofReal_one]
    have hu := ENNReal.ofReal_le_ofReal hμ
    rw [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top μ _),ENNReal.ofReal_one] at hu
    exact ENNReal.rpow_le_one hu (by positivity)
  simpa only [one_mul] using h (fun _ => 1) aestronglyMeasurable_const (fun _ => zero_le_one)
    zero_le_one h₀


end Gauge.Shot
end Critical.Shield.Method.Vary
