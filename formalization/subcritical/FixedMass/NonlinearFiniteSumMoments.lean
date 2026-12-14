import FixedMass.RoughIntegralMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Moment bounds for finite sums of possibly dependent cells with
distinct deterministic localization factors. -/

open Function MeasureTheory
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

theorem integral_norm_sum_pow_le {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I] [NormedAddCommGroup E]
    (μ : Measure Ω) (F : I → Ω → E) (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    {n : ℕ} (hn : 0 < n) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hMom : ∀ i, Integrable (fun ω ↦ ‖F i ω‖^n) μ ∧
      (∫ ω, ‖F i ω‖^n ∂μ) ≤ (w i)^n) :
    Integrable (fun ω ↦ ‖∑ i, F i ω‖^n) μ ∧
    (∫ ω, ‖∑ i, F i ω‖^n ∂μ) ≤ (∑ i, w i)^n := by
  have hLp (i : I) : MemLp (F i) n μ := by
    refine (integrable_norm_rpow_iff (hF i) (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top _)).1 ?_
    simpa only [ENNReal.toReal_natCast,Real.rpow_natCast] using (hMom i).1
  have hI : Integrable (fun ω ↦ ‖∑ i, F i ω‖^n) μ :=
    (memLp_finset_sum Finset.univ fun i _ ↦ hLp i).integrable_norm_pow hn.ne'
  refine ⟨hI,(eLpNorm_nonneg_nat_le_iff μ (fun _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ hw i) hn hI).1 ?_⟩
  rw [eLpNorm_norm]
  have hLp₀ (i : I) : eLpNorm (F i) n μ ≤ ENNReal.ofReal (w i) := by
    rw [← eLpNorm_norm]
    exact (eLpNorm_nonneg_nat_le_iff μ (fun _ ↦ norm_nonneg _) (hw i) hn (hMom i).1).2 (hMom i).2
  have hSum : (fun ω ↦ ∑ i, F i ω) = ∑ i, F i := by
    funext ω
    simp only [Finset.sum_apply]
  rw [hSum,ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i)]
  exact (eLpNorm_sum_le (fun i _ ↦ hF i) (by exact_mod_cast (show 1 ≤ n from hn))).trans
    (Finset.sum_le_sum fun i _ ↦ hLp₀ i)

end FixedMass
