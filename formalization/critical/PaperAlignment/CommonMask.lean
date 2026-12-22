import PaperAlignment.CommonRMS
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

def PointwisePrice (μ : Measure Z) (b : CellsData Z n) (p : ℝ) :=
  ∀ x : UnitTorus, (∫ z, b.m z x ∂μ) ≤ p

theorem pointwise_of_cells (h : ∀ i, μ.real (b.event i) ≤ p) :
    PointwisePrice μ b p := by
  intro x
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

def shade (γ r : ℝ) (x : UnitTorus) : C(UnitTorus,ℝ) :=
  ⟨fun y => Real.exp (-γ*(dist x y/r)), by fun_prop⟩

theorem shade_range {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (x y : UnitTorus) :
    shade γ r x y ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hγ.le) (div_nonneg dist_nonneg hr.le))⟩

theorem shade_volume {γ : ℝ} (hγ : 0 < γ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {r : ℝ}, 0 < r → ∀ x : UnitTorus,
      weight (shade γ r x) ≤ D*r^4 := by
  obtain ⟨D,hD,hd⟩ := exists_integral_unitTorus_radial_exp_le hγ
  refine ⟨D,hD,?_⟩
  intro r hr x
  rw [weight,← integral_add_left_eq_self (μ := ν) (shade γ r x) x]
  have hx (z : UnitTorus) : dist x (x+z) = dist z 0 := by
    rw [dist_comm]; simpa only [add_zero] using dist_add_left x z 0
  simpa only [shade,ContinuousMap.coe_mk,hx,neg_mul] using hd hr

def markedWeight (γ r : ℝ) (x : UnitTorus) (z : Z) :=
  weight (b.m z * shade γ r x)

theorem marked_range {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (x : UnitTorus) (z : Z) :
    markedWeight b γ r x z ∈ Icc (0:ℝ) 1 := by
  apply weight_range
  intro y
  exact ⟨mul_nonneg (b.range z y).1 (shade_range hγ hr x y).1,
    mul_le_one₀ (b.range z y).2 (shade_range hγ hr x y).1 (shade_range hγ hr x y).2⟩

theorem marked_int {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (x : UnitTorus) :
    Integrable (markedWeight b γ r x) μ := by
  letI : MeasurableSpace C(UnitTorus,ℝ) := borel _
  letI : BorelSpace C(UnitTorus,ℝ) := ⟨rfl⟩
  refine (integrable_const (1:ℝ)).mono'
    (weight_cont.measurable.comp (b.m_meas.mul measurable_const)).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (marked_range b hγ hr x z).1]
  exact (marked_range b hγ hr x z).2

theorem marked_le (h : PointwisePrice μ b p)
    {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (x : UnitTorus) :
    (∫ z, markedWeight b γ r x z ∂μ) ≤ p * weight (shade γ r x) := by
  letI : MeasurableSpace C(UnitTorus,ℝ) := borel _
  letI : BorelSpace C(UnitTorus,ℝ) := ⟨rfl⟩
  have he : Measurable (fun z : Z × UnitTorus => b.m z.1 z.2) :=
    continuous_eval.measurable.comp ((b.m_meas.comp measurable_fst).prodMk measurable_snd)
  let f := shade γ r x
  have hi : Integrable (Function.uncurry (fun z y => b.m z y * f y)) (μ.prod ν) := by
    refine (integrable_const (1:ℝ)).mono'
      (he.mul (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
      (.of_forall fun z => ?_)
    change ‖b.m z.1 z.2 * f z.2‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg (b.range _ _).1 (shade_range hγ hr x _).1)]
    exact mul_le_one₀ (b.range _ _).2 (shade_range hγ hr x _).1 (shade_range hγ hr x _).2
  simp only [markedWeight,weight,ContinuousMap.mul_apply]
  rw [integral_integral_swap hi,←integral_const_mul]
  have hf : Integrable f ν := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine integral_mono_of_nonneg ?_ (hf.const_mul p) ?_
  · exact .of_forall fun y => integral_nonneg fun z =>
      mul_nonneg (b.range z y).1 (shade_range hγ hr x y).1
  refine .of_forall fun y => ?_
  change (∫ z, b.m z y * f y ∂μ) ≤ p * f y
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h y) (shade_range hγ hr x y).1

end Critical.Shield.Reset
