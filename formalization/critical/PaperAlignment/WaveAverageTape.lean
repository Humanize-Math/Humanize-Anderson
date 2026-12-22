import PaperAlignment.WaveAverageTfour
import PaperAlignment.WaveAverageTintegral

/-! A tape representative for an actual R⁻⁶ heat kernel. The tape
normalization is used only to run the existing spatial estimates. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Stay.Source.EndpointKernel Cluster
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ξ}
  {j : ℕ} {N β w A C c B : ℝ} {a : Setup β}
  {K : Tape j → Edge → ℂ}

def unscaled (w : ℝ) (K : Tape j → Edge → ℂ) (z : Tape j) (p : Edge) : ℂ :=
  ((w^6:ℝ):ℂ)⁻¹ * K z p

theorem ScaledKernel.undo (h : ScaledKernel K w A C c) (hw : 0 < w) :
    ScaledKernel (unscaled w K) w A (C/w^6) c := by
  refine ⟨fun p => measurable_const.mul (h.meas p),?_,?_⟩
  · intro z x v
    rw [unscaled,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (h.size z x v) (by positivity :
      0 ≤ (w^6)⁻¹)).trans_eq (by ring)
  intro R hr z t x hx v
  rw [unscaled,unscaled,←mul_sub,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (h.localize hr hx v)
    (by positivity : 0 ≤ (w^6)⁻¹)).trans_eq (by ring)

theorem centered_cov {T : Ξ → Tape j} (h : ScaledKernel K w A C c)
    (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C) (ht : Measurable T) (p : Two) :
    cov Q (centeredRead Q T K ∘ T) p = covariance (Q : Measure Ξ) (K ∘ T) p := by
  let μ := (Q : Measure Ξ)
  let f (z : Ξ) := conj (K (T z) p.1)
  let g (z : Ξ) := K (T z) p.2
  let a := ∫ z, f z ∂μ
  let b := ∫ z, g z ∂μ
  have hh (q : Edge) := h.localKernel.bound T hw hc
    (by positivity : 0 ≤ w^4*C) ht q
  have hi : Integrable f μ := (hh p.1).conjugate.integrable
  have hj : Integrable g μ := (hh p.2).integrable
  have hk : Integrable (fun z => f z * g z) μ :=
    ((hh p.1).conjugate.product (hh p.2)).integrable
  change (∫ z, conj (K (T z) p.1 - ∫ x, K (T x) p.1 ∂μ) * (K (T z) p.2 - b) ∂μ) =
    (∫ z, f z * g z ∂μ) - a*b
  have he (z) : conj (K (T z) p.1 - ∫ x, K (T x) p.1 ∂μ) * (K (T z) p.2 - b) =
      (f z * g z - f z*b) - a*(g z - b) := by
    rw [map_sub,← integral_conj]
    change (f z - a) * (g z - b) = _
    ring
  simp_rw [he]
  erw [integral_sub (hk.sub (hi.mul_const b)) ((hj.sub (integrable_const b)).const_mul a),
    integral_sub hk (hi.mul_const b),integral_mul_const,integral_const_mul,
    integral_sub hj (integrable_const b),integral_const,measureReal_univ_eq_one,one_smul]
  change _ - a*(b-b) = _
  rw [sub_self,mul_zero,sub_zero]

end Critical.Shield.Reset.Comparison
end
