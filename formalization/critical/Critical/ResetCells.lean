import Critical.SeedPaint

/-! No counting loss is needed for the mass of a mask. At each
fixed physical point, the expectation is dominated by the activation
probability of its particular cell. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 420000
local notation "ν" => (volume : Measure UnitTorus)

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {n : ℕ} (b : CellsData Z n) {p : ℝ}

def weight (f : C(UnitTorus,ℝ)) := ∫ x, f x ∂ν

theorem weight_cont : Continuous weight := by
  refine continuous_iff_continuousAt.mpr fun f => ?_
  refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε,hε,?_⟩
  intro g hg
  rw [dist_eq_norm,weight,weight,← integral_sub
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine lt_of_le_of_lt ?_ hg
  rw [dist_eq_norm]
  exact (norm_integral_le_of_norm_le (integrable_const ‖g-f‖) (.of_forall fun x =>
    ContinuousMap.norm_coe_le_norm (g-f) x)).trans_eq (by simp)

theorem weight_range {f : C(UnitTorus,ℝ)} (h : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    weight f ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun x => (h x).1),?_⟩
  exact (integral_mono_of_nonneg (.of_forall fun x => (h x).1) (integrable_const (1:ℝ))
    (.of_forall fun x => (h x).2)).trans_eq (by simp)

theorem weight_integrable : Integrable (fun z => weight (b.m z)) μ := by
  letI : MeasurableSpace C(UnitTorus,ℝ) := borel _
  letI : BorelSpace C(UnitTorus,ℝ) := ⟨rfl⟩
  refine (integrable_const (1:ℝ)).mono'
    (weight_cont.measurable.comp b.m_meas).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (weight_range (b.range z)).1]
  exact (weight_range (b.range z)).2

theorem weight_le (h : ∀ i, μ.real (b.event i) ≤ p) :
    (∫ z, weight (b.m z) ∂μ) ≤ p := by
  letI : MeasurableSpace C(UnitTorus,ℝ) := borel _
  letI : BorelSpace C(UnitTorus,ℝ) := ⟨rfl⟩
  have he : Measurable (fun z : Z × UnitTorus => b.m z.1 z.2) :=
    continuous_eval.measurable.comp ((b.m_meas.comp measurable_fst).prodMk measurable_snd)
  have hi : Integrable (Function.uncurry (fun z x => b.m z x)) (μ.prod ν) := by
    refine (integrable_const (1:ℝ)).mono' he.aestronglyMeasurable (.of_forall fun z => ?_)
    change ‖b.m z.1 z.2‖ ≤ 1
    rw [Real.norm_of_nonneg (b.range z.1 z.2).1]
    exact (b.range _ _).2
  unfold weight
  rw [integral_integral_swap hi]
  refine (integral_mono_of_nonneg (.of_forall (fun x => integral_nonneg
    (fun z => (b.range z x).1))) (integrable_const p) (.of_forall fun x => ?_)).trans_eq
      (by simp)
  let E := b.event (b.label x)
  have hm := b.event_measurable (b.label x)
  refine (integral_mono_of_nonneg (.of_forall fun z => (b.range z x).1)
    ((integrable_const (1:ℝ)).indicator hm) (.of_forall fun z => ?_)).trans ?_
  · by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
      exact (b.range z x).2
    have hh : b.m z x = 0 := Classical.byContradiction fun hh => hz ⟨x,rfl,hh⟩
    rw [indicator_of_not_mem hz]
    exact hh.le
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  exact h _

end Critical.Shield.Reset
