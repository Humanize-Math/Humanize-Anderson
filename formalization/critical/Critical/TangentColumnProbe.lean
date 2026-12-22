import Critical.TangentColumnRestore
import FixedMass.PhysicalHeatModePairing

/-! Plane-wave pairing via a spatial row of the smoothed kernel. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open RealAxis.HeatSymbol
open Tangent Tangent.Cubic.Warm Tangent.Even
open scoped FixedMass NNReal InnerProductSpace
local instance tangentColumnProbeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a b : Contact Z δ) (z : Z)
local notation "I" => Grid 4
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "ν" => (volume : Measure UnitTorus)

variable {μ : Measure Z} [IsFiniteMeasure μ] {B τ : ℝ} (hτ : 0 < τ)
local notation "P" => torusFourierHeat (L:=1) τ hτ.le
local notation "p" => physicalHeatVector (L:=1) hτ

theorem plane_heat_bound {X : Z → H} (hm : AEStronglyMeasurable X μ)
    (ht : ∀ x : UnitTorus, Capped μ 2 (fun z => ⟪p x,X z⟫_ℂ) B) :
    Bound μ 2 (fun z => P (X z)) B := by
  let s := Real.log (Real.sqrt (16*τ))
  have hs : radiusTime s/16 = τ := by
    unfold radiusTime s
    rw [Real.exp_log (by positivity),Real.sq_sqrt (by positivity)]
    ring
  have he : P = torusFourierHeat (L:=1) (radiusTime s/16)
      (div_nonneg (Alarm.Mass.pos s).le (by norm_num)) := by congr 1; exact hs.symm
  have hf : p = waveTest s := by funext x; unfold waveTest; congr 1; exact hs.symm
  rw [he]
  rw [hf] at ht
  exact wash_bound hm ht

theorem plane_probe (T : Op) (k : I) (hk : τ*frequency k ≤ 1) (x : UnitTorus) :
    ‖⟪p x,T (e k)⟫_ℂ‖ ≤ Real.exp 1 *
      (∫ y, ‖physicalHeatSmoothedKernel hτ T (x,y)‖ ∂ν) := by
  let g := T.adjoint (p x)
  let d := Real.exp (τ*frequency k)
  have he : P ((d:ℂ) • e k) = e k := by
    unfold d
    rw [map_smul,torusFourierHeat_apply_unit_mode,smul_smul,torusHeatSymbol,
      Complex.ofReal_exp,← Complex.exp_add]
    change Complex.exp (_ + -((τ*frequency k:ℝ):ℂ)) • _ = _
    rw [add_neg_cancel,Complex.exp_zero,one_smul]
  have hi : Integrable (fun y => ‖physicalHeatSmoothedKernel hτ T (x,y)‖) ν :=
    ((continuous_physicalHeatSmoothedKernel hτ T).comp
      (continuous_const.prodMk continuous_id)).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change ‖⟪g,e k⟫_ℂ‖ ≤ _
  rw [← he,← torusFourierHeat_inner_symmetric,inner_smul_right,L2.inner_def,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul (Real.exp_le_exp.mpr hk) ?_ (norm_nonneg _) (Real.exp_pos _).le
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards [physicalHeat_apply_eventuallyEq_inner hτ g,torusOperatorMode_coe (L:=1) k]
    with y hy hk'
  have hu : ‖e k y‖ = 1 := by rw [hk'];simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [hu,mul_one,hy,norm_inner_symm]
  unfold g
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

end Critical.Shield.Method.Vary.Gauge.Shot
