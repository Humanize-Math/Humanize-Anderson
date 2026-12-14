import PAM4D.Torus
import PAM4D.HeatMoment

open MeasureTheory Set
open scoped Pointwise ENNReal

noncomputable section

namespace PAM4D

theorem periodCell_dilation {n : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ε • (periodCell (n := n) (L / ε)) = periodCell L := by
  have hLe : 0 < L / ε := div_pos hL hε
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hε.ne', periodCell_eq_pi hLe, periodCell_eq_pi hL]
  simp only [mem_univ_pi, Pi.smul_apply, smul_eq_mul, mem_Ico]
  constructor
  · intro h j
    constructor
    · exact nonneg_of_mul_nonneg_right (h j).1 (inv_pos.mpr hε)
    · exact (lt_div_iff₀ hε).mp ((h j).2) |> fun hj => by
        rwa [mul_comm ε⁻¹, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one] at hj
  · intro h j
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hε.le) (h j).1
    · rw [← div_eq_inv_mul]
      exact div_lt_div_of_pos_right (h j).2 hε

/-- Exact change of variables for the unnormalized Haar integral, using
    the same spatial dilation as the microscopic scaling. -/
theorem torusIntegral_dilation {L ε : ℝ} [hL : Fact (0 < L)] [Fact (0 < L / ε)]
    (hε : 0 < ε) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : PAMTorus L → F} (hf : StronglyMeasurable f) :
    (∫ x, f x) = ε ^ 4 •
      ∫ z : Coordinates 4 in periodCell (L / ε), f (torusProjection4 L (ε • z)) := by
  have hdim : Module.finrank ℝ (Coordinates 4) = 4 := by simp [Coordinates, Module.finrank_pi]
  have hsub := Measure.setIntegral_comp_smul volume (fun z : Coordinates 4 => f (torusProjection4 L z))
    (periodCell (L / ε)) hε.ne'
  rw [periodCell_dilation hL.out hε, hdim, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hε.le _))] at hsub
  rw [← (torusProjection4_measurePreserving L).map_eq,
    integral_map (torusProjection4_measurePreserving L).measurable.aemeasurable hf.aestronglyMeasurable,
    periodMeasure4, hsub, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_smul]

/-- Every periodic lift scales with the parabolic spatial radius, so the
    minimized heat weight agrees exactly before and after rescaling. -/
theorem periodHeatWeight_dilation {L ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (P : ℕ) (z : Coordinates 4) :
    periodHeatWeight L (ε * r) P (ε • z) = periodHeatWeight (L / ε) r P z := by
  unfold periodHeatWeight
  congr 1
  funext k
  have hg : gridPoint L k = ε • gridPoint (L / ε) k := by
    funext j
    change L * (k j : ℝ) = ε * (L / ε * (k j : ℝ))
    field_simp [hε.ne']
  rw [hg, ← smul_add]
  unfold heatWeight
  rw [squareSum_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hε]
  congr 3
  field_simp [hε.ne', hr.ne']
  ring

end PAM4D
