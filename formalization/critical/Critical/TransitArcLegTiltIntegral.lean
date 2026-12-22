import Critical.TransitArcLegTiltScale
import Critical.MaskSymbolKernel

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {s t x q h : ℝ}

open Trajectory.Body
local instance arcLegTiltIntegralOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a L : Coordinates.Kinetic}


open Shield.Alarm.Mass Trace Decay.MatrixLine.Tilt
variable {u w : ℝ}





local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "κ₀" => Shield.Symbol.kernel
variable {r : ℝ} {f : I → ℝ}
open scoped ContinuousMap

theorem legWaves_kernel (f : I → ℝ) (x y : UnitTorus) :
    legWaves f (x-y) = κ₀ (fun k => (f k:ℂ)) (x,y) := by
  rw [Shield.Symbol.kernel_sub,Shield.Symbol.kernel_zero]
  rfl

theorem legWaves_continuous (hf : Summable f) :
    Continuous (fun p : UnitTorus × UnitTorus => legWaves f (p.1-p.2)) := by
  have ha : Summable (fun k => ‖(f k:ℂ)‖) := by simpa only [Complex.norm_real] using hf.norm
  simp_rw [legWaves_kernel]
  exact Shield.Symbol.continuous_kernel ha

def legRows (hf : Summable f) : C(UnitTorus × UnitTorus, ℂ) :=
  ⟨fun p => conj (legWaves f (p.1-p.2)),Complex.continuous_conj.comp (legWaves_continuous hf)⟩

def legVector (hf : Summable f) (x : UnitTorus) := torusInitialDataL2 ((legRows hf).curry x)

theorem legVector_continuous (hf : Summable f) : Continuous (legVector hf) :=
  (ContinuousMap.toLp (E := ℂ) 2 ν₁ ℂ).continuous.comp (legRows hf).curry.continuous

theorem legVector_ae (hf : Summable f) (x : UnitTorus) : ⇑(legVector hf x) =ᵐ[ν₁]
    fun z => conj (legWaves f (x-z)) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) _ ((legRows hf).curry x)

theorem legVector_inner (hf : Summable f) (g : E₀) :
    (fun x => ⟪legVector hf x,g⟫_ℂ) =ᵐ[ν₁] ⇑(harmonics f g) := by
  have ha : Summable (fun k => ‖(f k:ℂ)‖) := by simpa only [Complex.norm_real] using hf.norm
  rw [Shield.Symbol.eq_kernel ha (harmonics f) (harmonics_repr hf)]
  apply Filter.EventuallyEq.trans _ (boundedIntegralKernelOperator_coe _ _ _ _).symm
  refine .of_forall fun x => ?_
  dsimp only [boundedIntegralKernelFn]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [legVector_ae hf x] with z hz
  rw [hz,RCLike.inner_apply]
  change g z * conj (conj (legWaves f (x-z))) = _
  rw [starRingEnd_self_apply,mul_comm,legWaves_kernel]

theorem legVector_heat (hf : Summable f) (hr : 0 < r) (g : E₀) (x : UnitTorus) :
    ⟪physicalHeatVector hr x,harmonics f g⟫_ℂ =
    ⟪legVector hf x,torusFourierHeat r hr.le g⟫_ℂ := by
  have he : harmonics f (torusFourierHeat r hr.le g) = torusFourierHeat r hr.le (harmonics f g) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [harmonics_repr hf,torusFourierHeat_repr,torusFourierHeat_repr,harmonics_repr hf,
      mul_left_comm]
  have hv := legVector_inner hf (torusFourierHeat r hr.le g)
  rw [he] at hv
  exact congrFun (Measure.eq_of_ae_eq
    ((physicalHeat_apply_eventuallyEq_inner hr (harmonics f g)).symm.trans hv.symm)
    ((continuous_physicalHeatVector hr).inner continuous_const)
    ((legVector_continuous hf).inner continuous_const)) x

theorem legWaves_convolution (hf : Summable f) (hr : 0 < r) (Q : Op) (x y : UnitTorus) :
    physicalHeatSmoothedKernel hr (harmonics f * Q) (x,y) =
      ∫ z : UnitTorus, legWaves f (x-z)*physicalHeatSmoothedKernel hr Q (z,y) := by
  let g := Q (physicalHeatVector hr y)
  change ⟪physicalHeatVector hr x,harmonics f g⟫_ℂ = _
  rw [legVector_heat hf hr g,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [legVector_ae hf x,physicalHeat_apply_eventuallyEq_inner hr g] with z hz h
  rw [hz,h,RCLike.inner_apply]
  change ⟪physicalHeatVector hr z,g⟫_ℂ * conj (conj (legWaves f (x-z))) = _
  rw [starRingEnd_self_apply,mul_comm]
  rfl

end Critical.LinearFlow.Meter
