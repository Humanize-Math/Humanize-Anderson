import Critical.RadialScalar
import Critical.AlarmMassGenerator

/-! Differentiation of the expected constant mode on a smooth arc. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 270000


variable {Z : Type} [MeasurableSpace Z] {V D : ℝ → Z → UnitTorusOperator}
    {a b : ℝ}


theorem Windowed.constant_moment (h : Windowed V) (a b : ℝ) :
    Nonempty (Moment a b (fun t => Kernel.constant (V t))) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨⟨‖Visit.Retained.observe‖ * C,mul_nonneg (norm_nonneg Visit.Retained.observe) hC,?_,?_,?_⟩⟩
  · intro t _ z
    rw [← Real.norm_eq_abs]
    exact (Visit.Retained.observe.le_opNorm (V t z)).trans (mul_le_mul_of_nonneg_left (hb t z) (norm_nonneg Visit.Retained.observe))
  · intro t _
    exact Complex.continuous_re.measurable.comp
      ((innerSL ℂ unitVector).measurable.comp (h.meas t unitVector))
  · intro z
    exact (Visit.Retained.observe.continuous.comp (h.cont z)).continuousOn

theorem Segment.constant_mode (h : Segment V D a b) (μ : Measure Z) [IsProbabilityMeasure μ] :
    ContinuousOn (fun t => ∫ z, Kernel.constant (V t) z ∂μ) (Icc a b) ∧
    ∀ x ∈ Ioo a b, HasDerivAt (fun t => ∫ z, Kernel.constant (V t) z ∂μ)
      (∫ z, Kernel.constant (D x) z ∂μ) x := by
  obtain ⟨v⟩ := h.value.constant_moment a b
  obtain ⟨d⟩ := h.change.constant_moment a b
  exact ⟨v.mean_cont,fun _ hx => v.mean_deriv d
    (fun s hs z => Visit.Retained.observe.hasFDerivAt.comp_hasDerivAt s (h.deriv s hs z)) hx⟩

end Critical.Shield.Alarm.Mass.Force
