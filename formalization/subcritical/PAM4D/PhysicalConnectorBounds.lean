import PAM4D.PhysicalConnector

/-!
# Absolute bound for the spatial connector
-/

open MeasureTheory
open scoped ContinuousMap

noncomputable section
namespace PAM4D

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X]
  [AddCommGroup X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The absolute connector mass is controlled by one Haar volume, one
connector \(L^1\) mass, and the two daughter sup norms. -/
theorem uvEndpointConnector_integral_norm_le {H : X → ℂ}
    (hH : Measurable H) (hHI : Integrable H μ) (l r : C(X, ℂ)) :
    (∫ z : X × X, ‖l z.1 * H (z.1 - z.2) * r z.2‖ ∂μ.prod μ) ≤
      μ.real Set.univ * ((∫ z, ‖H z‖ ∂μ) * (‖l‖ * ‖r‖)) := by
  have hI := (uvEndpointConnector_integrable μ hH hHI l r).norm
  rw [integral_prod _ hI]
  have hSlice (η : X) : (∫ ζ, ‖l η * H (η - ζ) * r ζ‖ ∂μ) ≤
      (∫ ζ, ‖H ζ‖ ∂μ) * (‖l‖ * ‖r‖) := by
    have hDomI := (hHI.comp_sub_left η).norm.mul_const (‖l‖ * ‖r‖)
    have hDom (ζ : X) : ‖l η * H (η - ζ) * r ζ‖ ≤ ‖H (η - ζ)‖ * (‖l‖ * ‖r‖) := by
      rw [norm_mul, norm_mul, mul_comm ‖l η‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (l.norm_coe_le_norm _) (r.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
    have hMeas : AEStronglyMeasurable (fun ζ ↦ ‖l η * H (η - ζ) * r ζ‖) μ :=
      ((measurable_const.mul (hH.comp (measurable_const.sub measurable_id))).mul
        r.continuous.measurable).norm.aestronglyMeasurable
    refine (integral_mono (hDomI.mono' hMeas (.of_forall fun ζ ↦ ?_)) hDomI hDom).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hDom ζ
    · rw [integral_mul_const, integral_sub_left_eq_self (fun ζ ↦ ‖H ζ‖) μ η]
  exact (integral_mono hI.integral_prod_left (integrable_const _) hSlice).trans_eq
    (by simp [mul_comm])

end PAM4D
