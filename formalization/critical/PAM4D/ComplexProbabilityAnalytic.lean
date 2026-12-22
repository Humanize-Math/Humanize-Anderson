import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Holomorphy of a locally dominated probability expectation
-/

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem aestronglyMeasurable_sample_deriv (F : ℂ → Ω → ℂ) (m : ℂ)
    (hM : ∀ z, AEStronglyMeasurable (F z) P) (hDiff : ∀ ω, DifferentiableAt ℂ (fun z ↦ F z ω) m) :
    AEStronglyMeasurable (fun ω ↦ deriv (fun z ↦ F z ω) m) P := by
  obtain ⟨z, hz⟩ := (𝓝[≠] m).exists_seq_tendsto
  apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ω ↦ slope (fun z ↦ F z ω) m (z n))
  · intro n
    simp only [slope_def_module]
    exact ((hM (z n)).sub (hM m)).const_smul ((z n - m)⁻¹ : ℂ)
  · exact .of_forall fun ω ↦ ((hasDerivAt_iff_tendsto_slope.mp (hDiff ω).hasDerivAt).comp hz)

/-- Complex differentiability passes through expectation under a common
local integrable envelope. Cauchy's estimate supplies the derivative
envelope on a smaller disc without an additional sample hypothesis. -/
theorem differentiableAt_integral_of_local_complex_envelope (F : ℂ → Ω → ℂ) {m : ℂ} {r : ℝ} (hr : 0 < r)
    {B : Ω → ℝ} (hB : Integrable B P)
    (hMeas : ∀ z, AEStronglyMeasurable (F z) P)
    (hDiff : ∀ ω z, z ∈ ball m r → DifferentiableAt ℂ (fun t ↦ F t ω) z)
    (hBound : ∀ ω z, z ∈ ball m r → ‖F z ω‖ ≤ B ω) :
    HasDerivAt (fun m ↦ ∫ ω, F m ω ∂P) (∫ ω, deriv (fun z ↦ F z ω) m ∂P) m := by
  have hr₄ : 0 < r / 4 := by positivity
  have hContain (z : ℂ) (hz : z ∈ ball m (r / 4)) : closedBall z (r / 4) ⊆ ball m r := by
    intro y hy
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hy
    exact (dist_triangle y z m).trans_lt (by linarith)
  have hD (ω : Ω) (z : ℂ) (hz : z ∈ ball m (r / 4)) :
      ‖deriv (fun t ↦ F t ω) z‖ ≤ B ω / (r / 4) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr₄ ?_ (fun y hy ↦ hBound ω y (hContain z hz (sphere_subset_closedBall hy)))
    have hOn : DifferentiableOn ℂ (fun t ↦ F t ω) (closedBall z (r / 4)) :=
      fun y hy ↦ (hDiff ω y (hContain z hz hy)).differentiableWithinAt
    exact (hOn.mono closure_ball_subset_closedBall).diffContOnCl
  have hAt (ω : Ω) (z : ℂ) (hz : z ∈ ball m (r / 4)) : HasDerivAt (fun t ↦ F t ω)
      (deriv (fun t ↦ F t ω) z) z :=
    (hDiff ω z (hContain z hz (mem_closedBall_self hr₄.le))).hasDerivAt
  have hFi : Integrable (F m) P := hB.mono' (hMeas m) (.of_forall fun ω ↦ hBound ω m (mem_ball_self hr))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hr₄ (.of_forall hMeas) hFi
    (aestronglyMeasurable_sample_deriv F m hMeas (fun ω ↦ hDiff ω m (mem_ball_self hr)))
    (.of_forall hD) (hB.div_const _) (.of_forall hAt)).2

end PAM4D
