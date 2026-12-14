import FixedMass.PoissonCandidateOccupancy
import Mathlib.MeasureTheory.Function.L2Space

/-! The squared Poisson count in the real Bochner form used in the
exceptional-score Cauchy–Schwarz estimate. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

theorem measurable_candidateConfiguration_count_real
    {X : Type*} [MeasurableSpace X] :
    Measurable (fun w : CandidateConfiguration X ↦ (w.1 : ℝ)) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun _ : Fin n → X ↦ (n : ℝ)) ⁻¹' S)
  exact measurable_const hS

theorem memLp_poissonCandidates_count_real
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    MemLp (fun w : CandidateConfiguration X ↦ (w.1 : ℝ)) 2 (poissonCandidates μ r) := by
  have hM : Measurable (fun w : CandidateConfiguration X ↦ (w.1 : ℝ)) :=
    measurable_candidateConfiguration_count_real
  apply (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr
  refine ⟨(hM.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have h (w : CandidateConfiguration X) : ENNReal.ofReal ‖(w.1 : ℝ)^2‖ = (w.1 : ℝ≥0∞)^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _),ENNReal.ofReal_pow (Nat.cast_nonneg w.1),ENNReal.ofReal_natCast]
  simp_rw [h]
  rw [lintegral_sq_poissonCandidates_count μ]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top ENNReal.coe_lt_top,ENNReal.coe_lt_top⟩

theorem integral_poissonCandidates_count_real
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    (∫ w : CandidateConfiguration X, (w.1 : ℝ) ∂poissonCandidates μ r) = (r : ℝ) := by
  have hI := (memLp_poissonCandidates_count_real μ r).integrable one_le_two
  have h := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun w ↦ Nat.cast_nonneg w.1)
  have hCount : (∫⁻ w : CandidateConfiguration X, (w.1 : ℝ≥0∞) ∂poissonCandidates μ r) = (r : ℝ≥0∞) := by
    simpa using lintegral_poissonCandidates_sum μ r (fun _ : X ↦ (1 : ℝ≥0∞)) measurable_const
  simp_rw [ENNReal.ofReal_natCast] at h
  rw [hCount] at h
  have hN : 0 ≤ ∫ w : CandidateConfiguration X, (w.1 : ℝ) ∂poissonCandidates μ r :=
    integral_nonneg fun w ↦ Nat.cast_nonneg w.1
  exact (ENNReal.ofReal_eq_ofReal_iff hN r.coe_nonneg).mp
    (by simpa only [ENNReal.ofReal_coe_nnreal] using h)

theorem integral_sq_poissonCandidates_count_real
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    (∫ w : CandidateConfiguration X, (w.1 : ℝ)^2 ∂poissonCandidates μ r) = (r : ℝ)^2+r := by
  have hI : Integrable (fun w : CandidateConfiguration X ↦ (w.1 : ℝ)^2) (poissonCandidates μ r) :=
    (memLp_two_iff_integrable_sq (measurable_candidateConfiguration_count_real
      (X := X)).aestronglyMeasurable).mp (memLp_poissonCandidates_count_real μ r)
  have h := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun w ↦ sq_nonneg (w.1 : ℝ))
  simp_rw [ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at h
  rw [lintegral_sq_poissonCandidates_count μ] at h
  have hR : ENNReal.ofReal ((r : ℝ)^2+r) = (r : ℝ≥0∞)^2+r := by
    rw [ENNReal.ofReal_add (sq_nonneg _) r.coe_nonneg,ENNReal.ofReal_pow r.coe_nonneg,ENNReal.ofReal_coe_nnreal]
  have hN : 0 ≤ ∫ w : CandidateConfiguration X, (w.1 : ℝ)^2 ∂poissonCandidates μ r :=
    integral_nonneg fun w ↦ sq_nonneg (w.1 : ℝ)
  exact (ENNReal.ofReal_eq_ofReal_iff hN (add_nonneg (sq_nonneg _) r.coe_nonneg)).mp (h.trans hR.symm)

end FixedMass
