import Critical.TransitArcLegThermal
import Critical.AlarmMassPair
import FixedMass.PhysicalHeatKernelForm

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegKernelSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegKernelProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

abbrev kernelBox (x y : UnitTorus) (w : ℝ) :=
  ((ν₁).restrict (testing w x)).prod ((ν₁).restrict (testing w y))

def kernelPower (x y : UnitTorus) (w : ℝ) (hr : 0 < r) (M : Op) :=
  ∫ p, ‖physicalHeatSmoothedKernel hr M p‖^2 ∂kernelBox x y w

def padded (hr : 0 < r) (M : Op) : Op :=
  torusFourierHeat r hr.le*M*torusFourierHeat r hr.le

theorem kernel_point (hr : 0 < r) (M : Op) (h : Inside u y w) (x : UnitTorus) :
    ‖⟪physicalHeatVector hr x,M (torusFourierHeat r hr.le u)⟫_ℂ‖^2 ≤
      (∫ z in testing w y, ‖physicalHeatSmoothedKernel hr M (x,z)‖^2 ∂ν₁)*‖u‖^2 := by
  let g := M.adjoint (physicalHeatVector hr x)
  let S := torusFourierHeat (L:=1) r hr.le
  have he : ballNorm y w (S g)^2 =
      ∫ z in testing w y, ‖physicalHeatSmoothedKernel hr M (x,z)‖^2 ∂ν₁ := by
    rw [ballNorm,restrictedTorusL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s:=testing w y) (physicalHeat_apply_eventuallyEq_inner hr g)]
      with z hz
    rw [hz,norm_inner_symm]
    unfold g
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [← he,← ContinuousLinearMap.adjoint_inner_left,← torusFourierHeat_inner_symmetric,
    norm_inner_symm,← mul_pow,mul_comm (ballNorm _ _ _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (inside_inner h) 2

theorem kernel_ball (hr : 0 < r) (M : Op) (h : Inside u y w) (x : UnitTorus) :
    ballNorm x w (padded hr M u)^2 ≤ kernelPower x y w hr M * ‖u‖^2 := by
  have hi : Integrable (fun p => ‖physicalHeatSmoothedKernel hr M p‖^2) (kernelBox x y w) := by
    unfold kernelBox
    exact ((continuous_physicalHeatSmoothedKernel hr M).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he := ((Lp.memLp (padded hr M u)).integrable_norm_pow (p:=2) (by decide)).integrableOn
    (s:=testing w x)
  rw [ballNorm,restrictedTorusL2_norm_sq,kernelPower,integral_prod _ hi,← integral_mul_const]
  refine integral_mono_ae he (hi.integral_prod_left.mul_const _) ?_
  filter_upwards [ae_restrict_of_ae (s:=testing w x)
    (physicalHeat_apply_eventuallyEq_inner hr (M (torusFourierHeat r hr.le u)))] with z hz
  rw [padded,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hz]
  exact kernel_point hr M h z

theorem kernel_pair (hr : 0 < r) (M : Op) (hu : Inside u y w) (hv : Inside v x w) :
    ‖⟪padded hr M u,v⟫_ℂ‖ ≤ Real.sqrt (kernelPower x y w hr M)*‖u‖*‖v‖ := by
  rw [norm_inner_symm,mul_comm _ ‖v‖]
  refine (inside_inner hv).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact (kernel_ball hr M hu x).trans (mul_le_mul_of_nonneg_right
    (Real.sq_sqrt (show 0 ≤ kernelPower x y w hr M from integral_nonneg fun _ => sq_nonneg _)).ge
    (sq_nonneg _))

end Critical.LinearFlow.Meter
