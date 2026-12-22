import PaperAlignment.PrefixThermalChange
import Critical.MeanBaseline
import FixedMass.PhysicalArityMassHeatInvariant

/-! The physical scalar is common to all observation widths. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthScalarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthScalarProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
    {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x : ℝ}



theorem baseline_σ_eq (μ : Measure Z) [IsProbabilityMeasure μ] (hi : Inputs V D a x) :
    baseline_σ μ V x = baseline μ V x := by
  obtain ⟨B,hB⟩ := hi.field.bound
  have he := physicalArityFullMass_one_eq_of_heat μ (short_time x) (peeling x) (abs_nonneg B)
    V hi.measurable (fun z => (hB z).trans (le_abs_self B))
  rw [baseline_σ,baseline,he]

theorem price_nonneg_σ (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :
    0 ≤ price_σ μ V x := projected_nonneg_σ _ _

end Critical.Shield.Alarm.Mass.Force.Mean
