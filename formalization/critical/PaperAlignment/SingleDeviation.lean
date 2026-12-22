import PaperAlignment.SingleRates
import PaperAlignment.SingleInterpolation
import PaperAlignment.WaveAverageAbsolute
import Critical.ReadMass

/-! Part II, §19. A same-sample absolute estimate and the cheap zero-mode
variance bound imply an absolute centered estimate for the actual test. -/
noncomputable section
namespace Critical.Single
open PAM4D FixedMass MeasureTheory Filter Topology Readout ProbabilityTheory
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

variable {μ : Law} {J : Fourier → ℝ} {M : ℝ}

theorem int_bounded (μ : Law) (hc : Continuous J) (hb : ∀ x, |J x| ≤ M) :
    Integrable J (μ : Measure Fourier) :=
  (integrable_const M).mono' hc.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))

theorem deviation_le_twice (hi : Integrable J (μ : Measure Fourier)) (b : ℝ) :
    deviation μ J ≤ 2*(∫ x, |J x - b| ∂(μ : Measure Fourier)) := by
  let c := ∫ x, J x ∂(μ : Measure Fourier)
  rw [two_mul]
  refine Absolute.triangle hi (integrable_const b) (integrable_const c) le_rfl ?_
  have h := norm_integral_le_integral_norm (μ := (μ : Measure Fourier))
    (fun x => J x - b)
  simp only [Real.norm_eq_abs,integral_sub hi (integrable_const b),integral_const,
    measureReal_univ_eq_one,one_smul] at h
  rw [Absolute.err,integral_const,measureReal_univ_eq_one,one_smul,abs_sub_comm]
  exact h

theorem finite_deviation {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {K : Ω → Fourier} {Z : Ω → ℝ} {a D ε : ℝ}
    (hc : Continuous J) (hb : ∀ x, |J x| ≤ M)
    (hk : Measurable K) (hm : ν.map K = (μ : Measure Fourier))
    (hZ : MemLp Z 2 ν) (hv : variance Z ν ≤ D)
    (he : Absolute.err ν (J ∘ K) (fun ω => -a * Z ω) ≤ ε) :
    deviation μ J ≤ 2 * (ε + |a| * Real.sqrt D) := by
  let c := ∫ x, Z x ∂ν
  have hi := int_bounded μ hc hb
  refine (deviation_le_twice hi (-a*c)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← hm,integral_map hk.aemeasurable
    ((hc.sub continuous_const).abs.measurable.aestronglyMeasurable)]
  have hf : Integrable (J ∘ K) ν := by rw [← hm] at hi; exact hi.comp_measurable hk
  refine Absolute.triangle hf ((hZ.integrable one_le_two).const_mul (-a))
    (integrable_const (-a*c)) he ?_
  unfold Absolute.err
  simp_rw [← mul_sub,abs_mul,abs_neg,integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((Waves.abs_mean_le hZ).trans (Real.sqrt_le_sqrt hv))
    (abs_nonneg _)

theorem power_balance {β C N : ℝ} (hb : 0 < β) (hN : 0 < N) (hC : 0 ≤ C) :
    |(β*N)^(1/4:ℝ)| * Real.sqrt (C/N) =
      β^(1/4:ℝ) * Real.sqrt C * N^(-(1/4:ℝ)) := by
  rw [abs_of_pos (by positivity),Real.mul_rpow hb.le hN.le,Real.sqrt_div hC,
    Real.sqrt_eq_rpow N, show -(1/4:ℝ) = 1/4-1/2 by norm_num,Real.rpow_sub hN]
  ring

theorem exp_le_quarter {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j in atTop, Real.exp (-c*scale j) ≤ scale j ^ (-(1/4:ℝ)) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/4:ℝ) c hc).comp scale_tendsto
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with j hj
  have hp := scale_pos j
  rw [Real.rpow_neg hp.le,← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact le_of_lt hj

end Critical.Single
