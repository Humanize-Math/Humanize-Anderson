import Critical.AlarmScaleActual

/-! The covariance mass is the actual variance of the constant mode.
In particular the removed diagonal has exactly the right coefficient. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.PairHeat
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairHeatProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
  {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x : ℝ}

def charge (μ : Measure Z) (V : Z → UnitTorusOperator) :=
  ProbabilityTheory.variance (Kernel.constant V) μ

def pair (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  tensor (I := Fin 2) μ V x

def cleared (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  residualPair μ V x (charge μ V)

theorem limited (h : Inputs V D a x) : Limited (fun _ : Fin 2 => V) := by
  obtain ⟨B,hB⟩ := h.field.bound
  exact ⟨fun _ => h.measurable,|B|,abs_nonneg _,
    fun _ z => (hB z).trans (le_abs_self B)⟩

theorem pair_mass (μ : Measure Z) [IsProbabilityMeasure μ]
    (h : Inputs V D a x) : (∫ z, pair μ V x z) = (charge μ V:ℂ) := by
  have hc : Measurable (Kernel.constant V) :=
    Complex.continuous_re.measurable.comp ((innerSL ℂ unitVector).measurable.comp h.field.meas)
  have hm : (∫ z, mark μ V z ∂μ) = 0 := by
    have he : mark μ V = projected μ V unitVector := funext fun z => (h.field.center_mode μ z).symm
    rw [he,scalar_zero μ h.field]
  have he := h.second_ends μ (h.mark_rep μ) (h.mark_rep μ)
  have hs (z : Ends (Fin 2)) : testing x ![(none,none),(none,none)] z = 1 := by
    simp [testing,Fin.prod_univ_two,test,leg]
  simp only [hs,one_mul] at he
  unfold pair
  rw [← he,uvOrderedCumulant_two]
  change ((∫ z, mark μ V z * mark μ V z ∂μ) -
    (∫ z, mark μ V z ∂μ) * ∫ z, mark μ V z ∂μ) = _
  rw [hm,zero_mul,sub_zero,charge,ProbabilityTheory.variance_eq_integral hc.aemeasurable,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with z
  rw [mark,centeredMode,sq,Complex.ofReal_mul]

theorem pair_cont (μ : Measure Z) [IsProbabilityMeasure μ]
    (h : Limited (fun _ : Fin 2 => V)) (x : ℝ) : Continuous (pair μ V x) :=
  h.cont μ (peeling x)

theorem cleared_cont (μ : Measure Z) [IsProbabilityMeasure μ]
    (h : Limited (fun _ : Fin 2 => V)) (x : ℝ) : Continuous (cleared μ V x) :=
  (pair_cont μ h x).sub (continuous_const.mul (smear_cont x))

omit [IsProbabilityMeasure μ] in
theorem cleared_shift (h : Stationary μ V x) (t : UnitTorus) (z : Ends (Fin 2)) :
    cleared μ V x (fun i => z i+t) = cleared μ V x z := by
  rw [cleared,residualPair,h,smear_shift]
  rfl

theorem cleared_zero (μ : Measure Z) [IsProbabilityMeasure μ]
    (h : Inputs V D a x) : (∫ z, cleared μ V x z) = 0 := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  change (∫ z, pair μ V x z - (charge μ V:ℂ)*smear x z) = 0
  rw [integral_sub ((pair_cont μ (limited h) x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((smear_cont x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _),
    integral_const_mul,smear_mass,mul_one,pair_mass μ h,sub_self]

end Critical.Shield.Alarm.Mass.Force.PairHeat
