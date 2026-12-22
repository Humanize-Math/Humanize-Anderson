import Critical.SpatialRestartGreenRule
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcEnergyDistanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}


open Alarm.OffBall.Source
open Spatial (shortCost shortCost_pos)
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod (μ₀) (μ₀))
local instance arcEnergyVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {w B : ℝ} (ψ : Fn)

private theorem rms_norm {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {f : Z → ℂ} (h : MemLp f 2 μ) :
    Real.sqrt (∫ p, ‖f p‖^2 ∂μ) = ‖h.toLp f‖ := by
  have hh {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (v : V) :
      (↑(‖v‖^2):ℂ) = ⟪v,v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  suffices hi : (∫ p, ‖f p‖^2 ∂μ) = ‖h.toLp f‖^2 by
    rw [hi,Real.sqrt_sq (norm_nonneg _)]
  apply Complex.ofReal_injective
  rw [hh,L2.inner_def,←integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with p hp
  rw [hp,hh]

def heatedSample (ht : 0 < τ) (T : Op) (p : PT) :=
  (Real.exp (ψ p.2):ℂ) * physicalHeatSmoothedKernel ht T p

theorem heated_sample_mem (ht : 0 < τ) (T : Op) :
    MemLp (heatedSample ψ ht T) 2 (ν₂) := by
  have hc : Continuous (heatedSample ψ ht T) :=
    (Complex.continuous_ofReal.comp (ψ.continuous.comp continuous_snd).rexp).mul (continuous_physicalHeatSmoothedKernel ht T)
  exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem heated_sample_norm (ht : 0 < τ) (T : Op) :
    Real.sqrt (Shot.Thermal.energy ht T 0 ψ) =
      ‖(heated_sample_mem ψ ht T).toLp (heatedSample ψ ht T)‖ := by
  rw [← rms_norm,Shot.Thermal.energy]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [heatedSample,Shot.Thermal.fee,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,ContinuousMap.zero_apply,
    Real.exp_zero,one_pow,one_mul,mul_pow]

theorem heated_sample_sub (ht : 0 < τ) (T U : Op) :
    heatedSample ψ ht (T-U) = heatedSample ψ ht T - heatedSample ψ ht U := by
  funext p
  let L : Op →L[ℂ] ℂ := (innerSL ℂ (physicalHeatVector ht p.1)).comp
    (ContinuousLinearMap.apply ℂ UV (physicalHeatVector ht p.2))
  change (Real.exp (ψ p.2):ℂ) * L (T-U) =
    (Real.exp (ψ p.2):ℂ) * L T - (Real.exp (ψ p.2):ℂ) * L U
  rw [map_sub,mul_sub]

theorem energy_triangle (ht : 0 < τ) (T U : Op) :
    Real.sqrt (Shot.Thermal.energy ht T 0 ψ) ≤
      Real.sqrt (Shot.Thermal.energy ht U 0 ψ) +
      Real.sqrt (Shot.Thermal.energy ht (T-U) 0 ψ) := by
  rw [heated_sample_norm,heated_sample_norm,heated_sample_norm]
  have h := (heated_sample_mem ψ ht T).sub (heated_sample_mem ψ ht U)
  have he : (heated_sample_mem ψ ht (T-U)).toLp (heatedSample ψ ht (T-U)) =
      (heated_sample_mem ψ ht T).toLp (heatedSample ψ ht T) -
      (heated_sample_mem ψ ht U).toLp (heatedSample ψ ht U) := by
    rw [← MemLp.toLp_sub]
    apply Lp.ext
    filter_upwards [(heated_sample_mem ψ ht (T-U)).coeFn_toLp,h.coeFn_toLp] with p hp hq
    rw [hp,hq,heated_sample_sub]
  rw [he,add_comm]
  exact sub_le_iff_le_add.mp (norm_sub_norm_le _ _)

end Critical.Shield.Method.Vary.Gauge.Board.Green
