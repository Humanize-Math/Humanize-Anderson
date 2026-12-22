import Critical.AlarmPairHeat
import Critical.MeterMomentGap

/-! The fourth moment of the centred scalar is the integral of the
fourth connected kernel plus the three pairings. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance meterScalarMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {κ K x J B H E : ℝ}


private theorem centered_four {X : Z → ℂ} (h : CBound X B)
    (hz : (∫ z, X z ∂μ) = 0) :
    (∫ z, X z ^ 4 ∂μ) =
      uvOrderedCumulant μ ![X,X,X,X]+3*(∫ z, X z ^ 2 ∂μ)^2 := by
  have he := split_four h h h h hz hz
  rw [covariance,hz,zero_mul,mul_zero,add_zero,add_zero,uvOrderedCumulant_two] at he
  change (∫ z, X z * X z * (X z * X z) ∂μ) -
      (∫ z, X z * X z ∂μ)*(∫ z, X z * X z ∂μ) =
    uvOrderedCumulant μ ![X,X,X,X]+
      ((∫ z, X z*X z ∂μ)-(∫ z, X z ∂μ)*(∫ z, X z ∂μ))*
      ((∫ z, X z*X z ∂μ)-(∫ z, X z ∂μ)*(∫ z, X z ∂μ)) +
      ((∫ z, X z*X z ∂μ)-(∫ z, X z ∂μ)*(∫ z, X z ∂μ))*
      ((∫ z, X z*X z ∂μ)-(∫ z, X z ∂μ)*(∫ z, X z ∂μ)) at he
  rw [hz,zero_mul,sub_zero] at he
  simp only [show ∀ x : ℂ, x^4 = x*x*(x*x) by intro x;ring,sq]
  linear_combination he

theorem scalar_four (h : Inputs V D a x) (μ : Measure Z) [IsProbabilityMeasure μ] :
    (((∫ z, centeredMode μ V z ^ 4 ∂μ):ℝ):ℂ) =
      (∫ z, tensor (I:=Fin 4) μ V x z) +
        3*((ProbabilityTheory.variance (Kernel.constant V) μ:ℝ):ℂ)^2 := by
  have hc : Measurable (Kernel.constant V) :=
    Complex.continuous_re.measurable.comp ((innerSL ℂ unitVector).measurable.comp h.field.meas)
  have hz : (∫ z, mark μ V z ∂μ) = 0 := by
    have he : mark μ V = projected μ V unitVector := funext fun z => (h.field.center_mode μ z).symm
    rw [he,scalar_zero μ h.field]
  obtain ⟨B,hB⟩ := h.field.center_bound μ
  have hb : CBound (mark μ V) |B| := by
    refine ⟨Complex.continuous_ofReal.measurable.comp (h.field.center_meas μ),abs_nonneg _,?_⟩
    intro z
    rw [mark,Complex.norm_real,Real.norm_eq_abs]
    exact (hB z).trans (le_abs_self _)
  have he := h.fourth_ends μ (h.mark_rep μ) (h.mark_rep μ) (h.mark_rep μ) (h.mark_rep μ)
  have hs (z : Ends (Fin 4)) : testing x ![(none,none),(none,none),(none,none),(none,none)] z = 1 := by
    apply Finset.prod_eq_one
    intro i _
    fin_cases i <;> simp [test,leg]
  simp only [hs,one_mul] at he
  have hh := centered_four hb hz
  rw [he] at hh
  rw [ProbabilityTheory.variance_eq_integral hc.aemeasurable,← integral_complex_ofReal,← integral_complex_ofReal]
  simp only [Complex.ofReal_pow]
  exact hh

end Critical.Shield.Alarm.Mass.Force
