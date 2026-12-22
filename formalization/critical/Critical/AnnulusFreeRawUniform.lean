import Critical.AnnulusFreeZone
import Critical.AnnulusPointPrice

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance whirlCellUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlCellUniformVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {n : ℕ} {N θ : ℝ} (v : View n N θ)


variable [NeZero n]

theorem raw_uniform (h : v.old = (1/(n:ℝ))^2) (x : UnitTorus) (i : Cell n) :
    ‖v.rawForm x i‖ ≤ Reading.report_bound.choose * (n:ℝ)^6 := by
  let C := Reading.report_bound.choose
  have hc : 0 ≤ C := Reading.report_bound.choose_spec.1
  have ht := v.active
  have hu : v.old ≤ 1 := by linarith only [v.spans,v.small]
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  show ‖v.rawForm x i‖ ≤ C * (n:ℝ)^6
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro T
  have h₀ (p : α × α) : ‖(v.kernel T p).re‖ ≤ C/v.old^2 * ‖T‖ := by
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hb : ‖(((v.old^3:ℝ):ℂ)*v.kernel T p)‖ ≤ C*v.old*‖T‖ :=
      Reading.report_bound.choose_spec.2 ht hu T p
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hb
    apply le_of_mul_le_mul_left _ (show 0 < v.old^3 by positivity)
    refine hb.trans_eq ?_
    field_simp
    ring
  rw [rawForm_apply,raw_stripe,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ((1/(n:ℝ))^2)⁻¹)]
  have he := norm_setIntegral_le_of_norm_le_const
    (μ:=π₀) (f:=fun p => (v.kernel T p).re)
    (measure_lt_top _ (stripe (1/(n:ℝ)) (tile x i))) (fun p _ => h₀ p)
  have he' := he.trans (mul_le_of_le_one_right (by positivity) ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one))
  refine (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ ((1/(n:ℝ))^2)⁻¹)).trans_eq ?_
  rw [h]
  field_simp
  ring

end Critical.Tangent.FreeSum.View
