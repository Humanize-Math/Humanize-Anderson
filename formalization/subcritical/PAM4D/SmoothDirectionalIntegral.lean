import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace PAM4D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Repeated derivatives in a fixed direction, with the original function at order zero. -/
def smoothDirectionalJet (d : E) (f : E → ℂ) : ℕ → E → ℂ
  | 0 => f
  | n + 1 => fun x => fderiv ℝ (smoothDirectionalJet d f n) x d

theorem smoothDirectionalJet_contDiff (d : E) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (smoothDirectionalJet d f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smoothDirectionalJet_hasDerivAt (d x : E) {f : E → ℂ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => smoothDirectionalJet d f n (x + t • d))
      (smoothDirectionalJet d f (n + 1) (x + s • d)) s := by
  have hline : HasDerivAt (fun t : ℝ => x + t • d) d s := by
    simpa only [one_smul] using ((hasDerivAt_id s).smul_const d).const_add x
  exact ((smoothDirectionalJet_contDiff d hf n).differentiable (by simp)
    (x + s • d)).hasFDerivAt.comp_hasDerivAt s hline

variable [MeasurableSpace E] [BorelSpace E]

/-- Differentiation of a jointly continuous parameter integral supported on a compact set. -/
theorem compactIntegral_hasDerivAt {μ : Measure E} [IsFiniteMeasure μ]
    {K : Set E} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) {F G : ℝ → E → ℂ}
    (hF : Continuous (fun p : ℝ × E => F p.1 p.2))
    (hG : Continuous (fun p : ℝ × E => G p.1 p.2))
    (hD : ∀ t x, HasDerivAt (fun s => F s x) (G t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, G t x ∂μ) t := by
  have hFs (s : ℝ) : Continuous (F s) := hF.comp (continuous_const.prodMk continuous_id)
  have hGs : Continuous (G t) := hG.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hFs t).continuousOn
  have hi : Integrable (F t) μ := (integrable_const B).mono'
    (hFs t).aestronglyMeasurable (hμ.mono hB)
  obtain ⟨D, hD'⟩ := (isCompact_Icc.prod hK : IsCompact (Icc (t - 1) (t + 1) ×ˢ K)).exists_bound_of_continuousOn
    hG.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : (0 : ℝ) < 1)
    (.of_forall fun s => (hFs s).aestronglyMeasurable) hi hGs.aestronglyMeasurable ?_
    (integrable_const D) (.of_forall fun x s _ => hD s x)).2
  filter_upwards [hμ] with x hx s hs
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  exact hD' (s, x) ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hx⟩

end PAM4D
