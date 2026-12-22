import PaperAlignment.CommonReference

/-! A comparison of measurement matrices in the original matrix cube.
The reference can be changed without resampling the potential. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {G H : KineticMatrix} {ε t : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ} {y : Contact Ω β}


namespace Reference
variable (p q : Reference y)

local notation "E₀" => torusOperatorMode 1 (0:Grid 4)

/-- Rescaled constant pairing at an arbitrary admissible measurement. -/
def scalar (w : Ω) : ℝ := y.S/y.base^2 * ((⟪E₀,p.R w E₀⟫_ℂ).re - y.base)

def scaledMass (μ : Measure Ω) : ℝ := ∫ w, p.scalar w ∂μ

theorem scalar_integrable (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable p.scalar μ := by
  have hm := (innerSL ℂ E₀).measurable.comp (p.measurable.apply_continuousLinearMap E₀)
  have hi : Integrable (fun w => (⟪E₀,p.R w E₀⟫_ℂ).re) μ := by
    refine Integrable.re (.mono' (integrable_const (‖E₀‖*(y.S/(β/2)*‖E₀‖)))
      hm.aestronglyMeasurable (.of_forall fun w => ?_))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((p.R w).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (p.bound w) (norm_nonneg _))) (norm_nonneg _))
  exact (hi.sub' (integrable_const _)).const_mul _

theorem scaled_change (hs : y.S ≤ 1) (he : 0 ≤ ε)
    (hd : ∀ i j, |p.G i j - q.G i j| ≤ ε) (w : Ω) :
    |p.scalar w - q.scalar w| ≤ (2048/β^2)*ε := by
  have ht := y.positive
  have hp := y.pos
  have hb := y.base_pos
  have hc : y.S ≤ 2*y.base := by
    have hh : Real.exp (-y.S) ≤ 1/(y.S+1) := by
      rw [Real.exp_neg,one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (Real.add_one_le_exp _)
    rw [y.base_eq]
    have hu : 1/(y.S+1) ≤ 1-y.S/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_of_le_one_right ht.le hs]
    linarith only [hh,hu]
  rw [scalar,scalar,← mul_sub,sub_sub_sub_cancel_right,← Complex.sub_re,← inner_sub_right,
    ← ContinuousLinearMap.sub_apply,abs_mul,abs_of_pos (div_pos ht (sq_pos_of_pos hb))]
  have hh := (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm E₀ ((p.R w - q.R w) E₀)).trans (mul_le_mul_of_nonneg_left
    ((p.R w - q.R w).le_opNorm E₀) (norm_nonneg E₀)))
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,one_mul] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans (p.inverse_norm q he hd w)) (by positivity)).trans ?_
  calc
    _ = (512*ε/β^2)*y.S^2/y.base^2 := by ring
    _ ≤ (512*ε/β^2)*(2*y.base)^2/y.base^2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hc 2) (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem mass_change (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hs : y.S ≤ 1) (he : 0 ≤ ε) (hd : ∀ i j, |p.G i j - q.G i j| ≤ ε) :
    |p.scaledMass μ - q.scaledMass μ| ≤ (2048/β^2)*ε := by
  rw [scaledMass,scaledMass,← integral_sub (p.scalar_integrable μ) (q.scalar_integrable μ)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((p.scalar_integrable μ).sub' (q.scalar_integrable μ)).abs
    (integrable_const _) (p.scaled_change q hs he hd)).trans ?_)
  rw [integral_const,measureReal_univ_eq_one,one_smul]

theorem physical_value (hh : p.heat = y.a) (h₀ : y.a.ω 0 = 1) (w : Ω) :
    p.scalar w = y.S * Alarm.Kernel.constant y.field w := by
  have h : IsDomainInverse (y.T w) (p.R w) := by
    rw [Contact.T,←hh]
    exact p.inverse w
  rw [scalar,h.unique (y.inverse w),y.scalar_moving h₀,←mul_assoc,
    div_mul_cancel₀ _ (sq_pos_of_pos y.base_pos).ne']

end Reference
end Critical.Shield.Reset
