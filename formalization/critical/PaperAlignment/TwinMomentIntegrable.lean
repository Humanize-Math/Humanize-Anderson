import PaperAlignment.WaveAverageQread

/-! The operator norm bound keeps the untruncated scalar observation
and its centered sixth power integrable for every fixed section. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Trajectory.FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {y : Contact (Space Ω) β}
open Waves Waves.Kernel
namespace Reference

open LinearFlow LinearFlow.Meter
variable (v : Reference y)
local notation "e₀" => torusOperatorMode 1

variable (Q : ProbabilityMeasure (Space Ω))
local notation "μ₀" => (Q : Measure (Space Ω))

theorem twin_integrable :
    MemLp (v.measureAt 1 0) 2 μ₀ ∧ Integrable
      (fun ω => |v.measureAt 1 0 ω - ∫ x, v.measureAt 1 0 x ∂μ₀|^6) μ₀ := by
  let a := coefficient y.S 1 0
  let D := ‖e₀ 0‖*(y.S/(β/2)*‖e₀ 0‖)
  have hh : MemLp (v.measureAt 1 0) (↑(6 : ℕ)) μ₀ := by
    refine MemLp.of_bound (v.measure_integrable Q 0).aestronglyMeasurable
      (‖a^2‖ * D + ‖a‖) (.of_forall fun ω => ?_)
    change ‖a^2 * (⟪e₀ 0,v.R ω (e₀ 0)⟫_ℂ).re - a‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul,Real.norm_eq_abs (Complex.re _)]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (norm_nonneg _)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((v.R ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (v.bound ω) (norm_nonneg _))) (norm_nonneg _))
  refine ⟨hh.mono_exponent (by norm_num),?_⟩
  have hc := hh.sub (memLp_const (∫ x, v.measureAt 1 0 x ∂μ₀))
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using hc.integrable_norm_pow (p:=6) (by decide)

end Reference
end Critical.Shield.Reset
end
