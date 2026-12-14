import FixedMass.PoissonInterpolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Increasing the last Poisson intensity increases the expectation of
every bounded statistic that increases under an insertion. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

noncomputable section
namespace FixedMass

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem integral_poissonCandidates_monotone_of_insert
    (F : CandidateConfiguration X → ℝ) (hF : StronglyMeasurable F) {B : ℝ}
    (hB : ∀ w, ‖F w‖ ≤ B) (hInsert : ∀ x w, F w ≤ F (insertCandidate x w)) :
    Monotone (fun r : ℝ≥0 ↦ ∫ w, F w ∂poissonCandidates μ r) := by
  let a (n : ℕ) := ∫ u, F (candidateMk n u) ∂Measure.pi (fun _ : Fin n ↦ μ)
  let G := poissonSeries a
  let H (t : ℝ) := ∫ x, ∫ w, F (insertCandidate x w) - F w ∂poissonCandidates μ t.toNNReal ∂μ
  have hDeriv (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivAt G (H t) t := by
    have h := hasDerivAt_poissonCandidates_integrated_insert μ F hF hB t.toNNReal
    simpa only [Real.coe_toNNReal t ht] using h
  have hMono : MonotoneOn G (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht ↦ (hDeriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hDeriv t (interior_subset ht)).deriv]
      exact integral_nonneg fun x ↦ integral_nonneg fun w ↦ sub_nonneg.mpr (hInsert x w)
  intro r s hrs
  change (∫ w, F w ∂poissonCandidates μ r) ≤ ∫ w, F w ∂poissonCandidates μ s
  rw [integral_poissonCandidates μ F hF hB r,integral_poissonCandidates μ F hF hB s]
  exact hMono r.coe_nonneg s.coe_nonneg (by exact_mod_cast hrs)

omit [IsProbabilityMeasure μ] in
theorem sum_insertCandidate {E : Type*} [AddCommMonoid E]
    (f : X → E) (x : X) (w : CandidateConfiguration X) :
    (∑ j : Fin (insertCandidate x w).1, f ((insertCandidate x w).2 j)) =
      f x + ∑ j : Fin w.1, f (w.2 j) := by
  change (∑ j : Fin (w.1+1), f
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (w.1+1) ↦ X) (0 : Fin (w.1+1))).symm (x,w.2) j)) = _
  rw [Fin.sum_univ_succAbove _ (0 : Fin (w.1+1))]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
    Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

theorem measureReal_prod_poissonCandidates_monotone_of_insert
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Set (Ω × CandidateConfiguration X)} (hS : MeasurableSet S)
    (hInsert : ∀ p x w, (p,w) ∈ S → (p,insertCandidate x w) ∈ S) :
    Monotone (fun r : ℝ≥0 ↦ (P.prod (poissonCandidates μ r)).real S) := by
  intro r s hrs
  have hSlice (p : Ω) : MeasurableSet (Prod.mk p ⁻¹' S) :=
    (measurable_const.prodMk measurable_id) hS
  have hW (p : Ω) : poissonCandidates μ r (Prod.mk p ⁻¹' S) ≤
      poissonCandidates μ s (Prod.mk p ⁻¹' S) := by
    let F := (Prod.mk p ⁻¹' S).indicator (fun _ ↦ (1 : ℝ))
    have hF : StronglyMeasurable F := (measurable_const.indicator (hSlice p)).stronglyMeasurable
    have hB (w : CandidateConfiguration X) : ‖F w‖ ≤ 1 := by
      by_cases hw : w ∈ Prod.mk p ⁻¹' S <;> simp [F,hw]
    have hUp (x : X) (w : CandidateConfiguration X) : F w ≤ F (insertCandidate x w) := by
      by_cases hw : w ∈ Prod.mk p ⁻¹' S
      · dsimp only [F]
        have hi : insertCandidate x w ∈ Prod.mk p ⁻¹' S := hInsert p x w hw
        rw [indicator_of_mem hw,indicator_of_mem hi]
      · change (Prod.mk p ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) w ≤ _
        rw [indicator_of_not_mem hw]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h := integral_poissonCandidates_monotone_of_insert μ F hF hB hUp hrs
    change (∫ w, (Prod.mk p ⁻¹' S).indicator (1 : CandidateConfiguration X → ℝ) w ∂poissonCandidates μ r) ≤
      ∫ w, (Prod.mk p ⁻¹' S).indicator (1 : CandidateConfiguration X → ℝ) w ∂poissonCandidates μ s at h
    rw [integral_indicator_one (hSlice p),integral_indicator_one (hSlice p)] at h
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  change (P.prod (poissonCandidates μ r)).real S ≤ (P.prod (poissonCandidates μ s)).real S
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [Measure.prod_apply hS, Measure.prod_apply hS]
  exact lintegral_mono hW

end FixedMass
