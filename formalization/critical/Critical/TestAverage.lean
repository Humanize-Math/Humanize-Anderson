import Critical.TestProjection
import Critical.FieldReturn
import Critical.SmoothCylinder

/-! Quantitative replacement of the damped observable, with separate
losses for finite projection and smooth approximation. -/
noncomputable section
namespace Critical.RealAxis
open PAM4D FixedMass MeasureTheory
open scoped FixedMass ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000

structure Controlled (s : ℝ) (g : Fourier → ℝ) : Prop extends SmoothCylinder g where
  cutoff : ∀ x y : Fourier, (∀ k ∈ testModes s, x k = y k) → g x = g y
  gradient : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ Real.exp (30*s)*dist x y

def approximationCost (s t : ℝ) :=
  Real.exp (-22*s) * (testModes.constant * Real.exp (5*t)) + 2*Real.exp (-10*s)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a s : ℝ} {b : Record.Band φ W N D ξ a}

theorem projection_error (y : b.Observation) {f g : Fourier → ℝ} (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ 1) (hl : ∀ z w, |f z - f w| ≤ dist z w)
    (hg : Controlled s g)
    (ha : ∀ z, |f (Cylindrical.project (testModes s) z) - g z| ≤ 2*Real.exp (-10*s)) :
    |(∫ z, f z ∂(y.physical.damped : Measure Fourier)) -
      ∫ z, g z ∂(y.physical.damped : Measure Fourier)| ≤ approximationCost s (ξ*N) := by
  let μ : Measure Fourier := y.physical.damped
  have hi : Integrable f μ :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hj : Integrable g μ :=
    (integrable_const (1:ℝ)).mono' hg.continuous.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hg.bound z)
  rw [← integral_sub hi hj,← Real.norm_eq_abs]
  have hr := realPart_lipschitz.continuous
  have hc : Continuous (fun z => f z - g z) := hf.sub hg.continuous
  have hr' : Continuous (fun z => f (realPart z) - g (realPart z)) := hc.comp hr
  letI := y.physical.space
  unfold μ
  rw [Return.damped,ProbabilityMeasure.toMeasure_map,
    integral_map hr.measurable.aemeasurable hc.aestronglyMeasurable,
    Return.complexDamped,ProbabilityMeasure.toMeasure_map,
    integral_map y.physical.my.aemeasurable hr'.aestronglyMeasurable]
  refine (norm_integral_le_of_norm_le (integrable_const (approximationCost s (ξ*N))) ?_).trans_eq ?_
  · refine Filter.Eventually.of_forall fun z => ?_
    let R := (y.heat.z z).DH
    let x := realPart (kernel16 R)
    change ‖f x - g x‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (abs_sub_le (f x) (f (Cylindrical.project (testModes s) x)) (g x)).trans
      (add_le_add ((hl _ _).trans ((testModes.tail s R).trans ?_)) (ha x))
    have ht : ‖R‖ ≤ Real.exp (5*(ξ*N)) := by
      refine (y.heat.H.atDamping_norm _ (Real.exp_pos _) z).trans_eq ?_
      rw [neg_mul,Real.exp_neg,inv_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
      torusOperatorKernelH5_norm_le.choose_spec.1) (Real.exp_pos _).le
  · rw [integral_const,measureReal_univ_eq_one,one_smul]

end Critical.RealAxis
