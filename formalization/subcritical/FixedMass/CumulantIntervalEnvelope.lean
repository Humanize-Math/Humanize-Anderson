import FixedMass.CumulantClockDuhamel

/-! Applying a scalar source envelope to a fixed-radius Duhamel
inequality. -/

open Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

theorem cumulantIntervalEnvelope_le {a b T C x y : ℝ} (hab : a ≤ b)
    (G D : ℝ → ℝ) (hG : IntegrableOn G (Ioc a b)) (hD : IntegrableOn D (Ioc a b))
    (hFlow : y ≤ x+∫ s in Ioc a b,G s)
    (hPoint : ∀ s ∈ Ioo a b, G s ≤ C*Real.exp (-2*(T-s))*D s) :
    y ≤ x+C*(∫ s in Ioc a b,Real.exp (-2*(T-s))*D s) := by
  have hW : Continuous (fun s : ℝ => C*Real.exp (-2*(T-s))) := by fun_prop
  have hWI : IntegrableOn (fun s => (C*Real.exp (-2*(T-s)))*D s) (Ioc a b) := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp ?_
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hD).continuousOn_mul hW.continuousOn
  refine hFlow.trans (add_le_add_left ?_ _)
  rw [← integral_const_mul]
  simp_rw [← mul_assoc]
  refine integral_mono_ae (μ := (volume : Measure ℝ).restrict (Ioc a b)) hG hWI ?_
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo).mono hPoint

end FixedMass
