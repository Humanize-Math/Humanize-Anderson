import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian
import PAM4D.Gaussian

/-! Exponential integrability from the scalar Gaussian characteristic function. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FixedMass

private theorem integrable_exp_mul_gaussian (v : ℝ≥0) (a : ℝ) :
    Integrable (fun x : ℝ => Real.exp (a * x)) (gaussianReal 0 v) := by
  classical
  by_contra hn
  have h := mgf_gaussianReal (X := id) (p := gaussianReal 0 v)
    (by simp : (gaussianReal 0 v).map id = gaussianReal 0 v) a
  unfold mgf at h
  simp only [id_eq, zero_mul, zero_add] at h
  rw [integral_undef hn] at h
  exact (Real.exp_pos _).ne' h.symm

/-- A finite real law with a centered Gaussian characteristic function
has exponential moments of the absolute value, including at variance zero. -/
theorem integrable_exp_abs_of_centeredGaussianChar {μ : Measure ℝ} [IsFiniteMeasure μ]
    {v : ℝ} (hv : 0 ≤ v) (hchar : ∀ t, charFun μ t = PAM4D.centeredGaussianChar v t) (a : ℝ) :
    Integrable (fun x : ℝ => Real.exp (a * |x|)) μ := by
  have heq : μ = gaussianReal 0 v.toNNReal := by
    apply Measure.ext_of_charFun
    funext t
    rw [hchar t, charFun_gaussianReal, PAM4D.centeredGaussianChar]
    congr 1
    push_cast
    simp [Real.toNNReal_of_nonneg hv, neg_div]
  rw [heq]
  have hcont : Continuous (fun x : ℝ => Real.exp (a * |x|)) := by fun_prop
  refine ((integrable_exp_mul_gaussian v.toNNReal a).add
    (integrable_exp_mul_gaussian v.toNNReal (-a))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, show a * -x = -a * x by ring]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- The same statement for a real random variable given through its law. -/
theorem integrable_exp_abs_of_map_centeredGaussianChar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {v : ℝ} (hv : 0 ≤ v) (hchar : ∀ t, charFun (μ.map X) t = PAM4D.centeredGaussianChar v t)
    (a : ℝ) : Integrable (fun x => Real.exp (a * |X x|)) μ := by
  letI : IsFiniteMeasure (μ.map X) := μ.isFiniteMeasure_map X
  exact (integrable_exp_abs_of_centeredGaussianChar hv hchar a).comp_aemeasurable hX

/-- Exponential integrability in a coordinate follows from the values of
the joint characteristic function on that axis. -/
theorem integrable_exp_abs_coordinate_of_centeredGaussianChar {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (i : Fin n) {v : ℝ} (hv : 0 ≤ v)
    (hchar : ∀ t, charFun μ (EuclideanSpace.single i t) = PAM4D.centeredGaussianChar v t)
    (a : ℝ) : Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (a * |x i|)) μ := by
  let π (x : EuclideanSpace ℝ (Fin n)) : ℝ := x i
  have hπ : Measurable π := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.measurable
  refine integrable_exp_abs_of_map_centeredGaussianChar hπ.aemeasurable hv (fun t => ?_) a
  have hf : Continuous (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by fun_prop
  rw [← hchar t, charFun_apply_real, charFun_apply, integral_map hπ.aemeasurable hf.aestronglyMeasurable]
  simp [π, EuclideanSpace.inner_single_right, mul_comm (t : ℂ)]

end FixedMass
