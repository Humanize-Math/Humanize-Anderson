import Critical.SpatialRestartGreenHeat

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

local notation "μ" => (volume : Measure UnitTorus)
local notation "π₀" => (Measure.prod (μ) (μ))
open Spatial (shortCost shortCost_pos)

private def heatEntry {t : ℝ} (ht : 0 < t) (hτ : 0 < τ) (T : Op) (ψ : Fn) (p : PT) :=
  Shot.Thermal.fee 0 ψ p * ‖⟪physicalHeatVector ht p.1,T (physicalHeatVector hτ p.2)⟫_ℂ‖^2

private theorem heatEntry_int {t : ℝ} (ht : 0 < t) (hτ : 0 < τ) (T : Op) (ψ : Fn) :
    Integrable (heatEntry ht hτ T ψ) (π₀) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  exact (fee_cont 0 ψ).mul ((((continuous_physicalHeatVector (L:=1) ht).comp continuous_fst).inner
    (T.continuous.comp ((continuous_physicalHeatVector (L:=1) hτ).comp continuous_snd))).norm.pow 2)

private theorem row {t : ℝ} (ht : 0 < t) (hτ : 0 < τ) (T : Op) (ψ : Fn) (x : UnitTorus) :
    (∫ y, heatEntry ht hτ T ψ (x,y) ∂μ) =
      ‖Decay.weight ψ (torusFourierHeat τ hτ.le (T.adjoint (physicalHeatVector ht x)))‖^2 := by
  rw [← complexL2_integral_norm_sq]
  apply integral_congr_ae
  let v := T.adjoint (physicalHeatVector ht x)
  filter_upwards [weight_eval ψ (torusFourierHeat τ hτ.le v), physicalHeat_apply_eventuallyEq_inner hτ v] with y he hy
  rw [he,mul_pow,hy,norm_inner_symm]
  unfold v
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [heatEntry,Shot.Thermal.fee,ContinuousMap.zero_apply,Real.exp_zero,one_pow,one_mul]

private theorem column {t : ℝ} (ht : 0 < t) (hτ : 0 < τ) (T : Op) (ψ : Fn) (y : UnitTorus) :
    (∫ x, heatEntry ht hτ T ψ (x,y) ∂μ) =
      Real.exp (ψ y)^2 * ‖torusFourierHeat t ht.le (T (physicalHeatVector hτ y))‖^2 := by
  rw [← complexL2_integral_norm_sq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht (T (physicalHeatVector hτ y))] with x hx
  rw [hx]
  simp only [heatEntry,Shot.Thermal.fee,ContinuousMap.zero_apply,Real.exp_zero,one_pow,one_mul]

theorem energy_half (hτ : 0 < τ) (T : Op) {ψ : Fn} {k : ℝ} (h : Decay.Gauge ψ k)
    (hs : τ*(4*k)^2 ≤ 1) :
    Shot.Thermal.energy (add_pos hτ hτ) T 0 ψ ≤ shortCost^2 * Shot.Thermal.energy hτ T 0 ψ := by
  let ht := add_pos hτ hτ
  have hr : (∫ p, heatEntry ht ht T ψ p ∂π₀) ≤
      shortCost^2 * (∫ p, heatEntry ht hτ T ψ p ∂π₀) := by
    have ha := heatEntry_int ht ht T ψ
    have hb := heatEntry_int ht hτ T ψ
    rw [integral_prod _ ha,integral_prod _ hb,← integral_const_mul]
    refine integral_mono ha.integral_prod_left (hb.integral_prod_left.const_mul _) ?_
    intro x
    dsimp only
    rw [row,row,←torusFourierHeat_unit_add_apply hτ.le hτ.le,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (heat_growth hτ h hs _) 2
  have hc : (∫ p, heatEntry ht hτ T ψ p ∂π₀) ≤ (∫ p, heatEntry hτ hτ T ψ p ∂π₀) := by
    have ha := heatEntry_int ht hτ T ψ
    have hb := heatEntry_int hτ hτ T ψ
    rw [integral_prod_symm _ ha,integral_prod_symm _ hb]
    refine integral_mono ha.integral_prod_right hb.integral_prod_right ?_
    intro y
    dsimp only
    rw [column,column,←torusFourierHeat_unit_add_apply hτ.le hτ.le]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (sq_nonneg _)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _))
  exact hr.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))

end Critical.Shield.Method.Vary.Gauge.Board.Green
