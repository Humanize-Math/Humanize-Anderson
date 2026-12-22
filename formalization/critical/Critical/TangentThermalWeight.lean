import Critical.TransitHeatAction
import Critical.DecayCost
import Critical.AnnulusBallRMS
import FixedMass.PhysicalExponentialTailIntegral

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance thermalWeightInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance thermalTorusVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "Ends" => UnitTorus × UnitTorus
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
variable {t : ℝ} (ht : 0 < t) (T : Op) (a b : Fn)
def fee (p : Ends) := Real.exp (a p.1)^2 * Real.exp (b p.2)^2

theorem fee_nn (p : Ends) : 0 ≤ fee a b p := by unfold fee; positivity

theorem fee_cont : Continuous (fee a b) := by
  unfold fee
  fun_prop

theorem weight_eval (f : H) :
    ∀ᵐ x ∂μ₀, ‖Decay.weight a f x‖ = Real.exp (a x)*‖f x‖ := by
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight a) f] with x hx
  rw [hx,norm_mul]
  change ‖(Real.exp (a x) : ℂ)‖ * _ = _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

def energy (ht : 0 < t) (T : Op) (a b : Fn) :=
  ∫ p, fee a b p * ‖physicalHeatSmoothedKernel ht T p‖^2 ∂ν₂

theorem energy_nn : 0 ≤ energy ht T a b :=
  integral_nonneg fun p => mul_nonneg (fee_nn a b p) (sq_nonneg _)

/-- A separate localization on each side avoids any loss proportional
to the distance between the two tested points. -/
theorem apply_weighted (f : H) :
    let S := torusFourierHeat (L:=1) t ht.le
    ‖Decay.weight a (S (T (S (Decay.weight b f))))‖^2 ≤ energy ht T a b * ‖f‖^2 := by
  intro S
  let V := physicalHeatVector (L := 1) ht
  let K := physicalHeatSmoothedKernel ht T
  have he : Integrable (fun p => fee a b p * ‖K p‖^2) ν₂ :=
    ((fee_cont a b).mul ((continuous_physicalHeatSmoothedKernel ht T).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun x => ‖Decay.weight a (S (T (S (Decay.weight b f)))) x‖^2) μ₀ :=
    (Lp.memLp (Decay.weight a (S (T (S (Decay.weight b f)))))).integrable_norm_pow (p := 2) (by decide)
  rw [← complexL2_integral_norm_sq,energy,integral_prod _ he,← integral_mul_const]
  refine integral_mono_ae hc (he.integral_prod_left.mul_const _) ?_
  filter_upwards [weight_eval a (S (T (S (Decay.weight b f)))),
    physicalHeat_apply_eventuallyEq_inner ht (T (S (Decay.weight b f)))] with x hy hx
  let g := T.adjoint (V x)
  have hu : ‖Decay.weight b (S g)‖^2 = ∫ y, Real.exp (b y)^2 * ‖K (x,y)‖^2 ∂μ₀ := by
    rw [← complexL2_integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [weight_eval b (S g), physicalHeat_apply_eventuallyEq_inner ht g] with y he hy'
    rw [he,mul_pow,hy',norm_inner_symm]
    unfold g
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  change ‖Decay.weight a (S (T (S (Decay.weight b f)))) x‖^2 ≤
    (∫ y, (Real.exp (a x)^2 * Real.exp (b y)^2) * ‖K (x,y)‖^2 ∂μ₀)*‖f‖^2
  simp_rw [mul_assoc (Real.exp (a x)^2) (Real.exp (b _)^2)]
  rw [hy,mul_pow,hx,integral_const_mul,← hu,mul_assoc,← mul_pow ‖Decay.weight b (S g)‖ ‖f‖,
    ← ContinuousLinearMap.adjoint_inner_left,← torusFourierHeat_inner_symmetric,
    weight_sym]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (Decay.weight b (S g)) f) 2) (sq_nonneg _)

theorem weighted_pair (f g : H) :
    let S := torusFourierHeat (L:=1) t ht.le
    ‖⟪S (Decay.weight a f),T (S (Decay.weight b g))⟫_ℂ‖ ≤
      ‖f‖ * (Real.sqrt (energy ht T a b) * ‖g‖) := by
  intro S
  rw [torusFourierHeat_inner_symmetric,← weight_sym]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg f))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (energy_nn ht T a b)]
  exact apply_weighted ht T a b g

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal
