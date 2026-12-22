import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Smooth approximation preserving the bounded Lipschitz unit ball

Use the same positive probability kernel for all points. Translating
both arguments by the same integration variable preserves distance,
so averaging also preserves the original Lipschitz constant.
-/
noncomputable section
namespace Critical
open ContinuousLinearMap Metric MeasureTheory
open scoped ContDiff Convolution

theorem smooth_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (hb : ∀ z, |f z| ≤ 1)
    (hl : ∀ z w, |f z - f w| ≤ dist z w) {ε : ℝ} (he : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, |g z| ≤ 1) ∧
      (∀ z w, |g z - g w| ≤ dist z w) ∧ ∀ z, |f z - g z| ≤ ε := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨ε/2,ε,half_pos he,half_lt_self he⟩
  let g (z : E) := ∫ x, φ.normed μ x * f (z-x) ∂μ
  have hf : Continuous f := by
    have hh : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun z w => by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hl z w
    exact hh.continuous
  have hi (z : E) : Integrable (fun x => φ.normed μ x * f (z-x)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed hf.locallyIntegrable z
  have avg (u : E → ℝ) (K : ℝ) (hu : ∀ x, |u x| ≤ K) :
      |∫ x, φ.normed μ x * u x ∂μ| ≤ K := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      ((φ.integrable_normed (μ := μ)).mul_const K) ?_).trans_eq ?_
    · apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (φ.nonneg_normed x)]
      exact mul_le_mul_of_nonneg_left (hu x) (φ.nonneg_normed x)
    · rw [integral_mul_const,φ.integral_normed,one_mul]
  refine ⟨g,?_,fun z => avg (fun x => f (z-x)) 1 (fun _ => hb _),?_,?_⟩
  · change ContDiff ℝ ∞ (φ.normed μ ⋆[lsmul ℝ ℝ,μ] f)
    exact φ.hasCompactSupport_normed.contDiff_convolution_left _
      φ.contDiff_normed hf.locallyIntegrable
  · intro z w
    unfold g
    rw [← integral_sub (hi z) (hi w)]
    simp only [← mul_sub]
    refine avg (fun x => f (z-x) - f (w-x)) (dist z w) (fun x => ?_)
    exact (hl _ _).trans_eq (by simp only [dist_eq_norm,sub_sub_sub_cancel_right])
  · intro z
    rw [abs_sub_comm,← Real.dist_eq]
    change dist ((φ.normed μ ⋆[lsmul ℝ ℝ,μ] f) z) (f z) ≤ ε
    apply φ.dist_normed_convolution_le hf.aestronglyMeasurable
    intro x hx
    rw [Real.dist_eq]
    exact (hl x z).trans (mem_ball.mp hx).le

end Critical
