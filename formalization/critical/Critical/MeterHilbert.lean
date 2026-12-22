import Critical.MeterBalances

/-! The terminal quadratic pairing is bounded by the two-variable
square integral of the actual doubly smoothed operator kernel. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Shot

local notation "μ" => (volume : Measure UnitTorus)

def energy {t : ℝ} (ht : 0 < t) (T : UnitTorusOperator) :=
  ∫ x, ‖physicalHeatSmoothedKernel ht T x‖^2 ∂((μ).prod μ)

theorem action {t : ℝ} (ht : 0 < t) (T : UnitTorusOperator) (f : UnitTorusL2) :
    ‖torusFourierHeat t ht.le (T (torusFourierHeat t ht.le f))‖^2 ≤
      energy ht T * ‖f‖^2 := by
  let S := torusFourierHeat (L := 1) t ht.le
  let H := physicalHeatVector (L := 1) ht
  let K := physicalHeatSmoothedKernel ht T
  have he : Integrable (fun x => ‖K x‖^2) ((μ).prod μ) :=
    ((continuous_physicalHeatSmoothedKernel ht T).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun x => ‖S (T (S f)) x‖^2) μ :=
    (Lp.memLp (S (T (S f)))).integrable_norm_pow (p := 2) (by decide)
  rw [← complexL2_integral_norm_sq,energy,integral_prod _ he,← integral_mul_const]
  refine integral_mono_ae hc (he.integral_prod_left.mul_const _) ?_
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht (T (S f))] with x hx
  let g := T.adjoint (H x)
  have hu : ‖S g‖^2 = ∫ y, ‖K (x,y)‖^2 ∂μ := by
    rw [← complexL2_integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [physicalHeat_apply_eventuallyEq_inner ht g] with y hy
    rw [hy,norm_inner_symm]
    unfold g
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  change ‖S (T (S f)) x‖^2 ≤ (∫ y, ‖K (x,y)‖^2 ∂μ)*‖f‖^2
  rw [hx,← hu,← mul_pow,← ContinuousLinearMap.adjoint_inner_left,
    ← torusFourierHeat_inner_symmetric]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

theorem pairing {t : ℝ} (ht : 0 < t) (T : UnitTorusOperator) (f : UnitTorusL2) :
    (⟪T (torusFourierHeat t ht.le f),torusFourierHeat t ht.le f⟫_ℂ).re^2 ≤
      energy ht T * (‖f‖^2)^2 := by
  rw [← torusFourierHeat_inner_symmetric,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _)
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) 2).trans ?_
  rw [mul_pow,sq (‖f‖^2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (action ht T f) (sq_nonneg _)

end Shot
end Gauge
end Critical.Shield.Method.Vary
