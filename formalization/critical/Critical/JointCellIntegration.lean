import Critical.JointCellMoment

/-! A difference of fields at fixed potential uses the two fields
at the endpoints. Only the free connector varies under the integral. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcIntegrationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 350000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


variable {V U : Z → UnitTorusOperator}

theorem Moment.sum (hp : 0 < p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Moment μ p F A) (hg : Moment μ p G B)
    {Y : Z → ℝ} (hy : Measurable Y) (h : ∀ z, |Y z| ≤ |F z| + |G z|) :
    Moment μ p Y (4*(A+B)) := by
  have hh (z) : |Y z|^p ≤ 2^p*(|F z|^p+|G z|^p) := by
    have hu : |Y z| ≤ 2*max |F z| |G z| := by
      linarith only [h z,le_max_left |F z| |G z|,le_max_right |F z| |G z|]
    refine (pow_le_pow_left₀ (abs_nonneg _) hu p).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases max_choice |F z| |G z| with h|h
    · rw [h]; exact le_add_of_nonneg_right (by positivity)
    · rw [h]; exact le_add_of_nonneg_left (by positivity)
  have hi := (hf.1.add hg.1).const_mul ((2:ℝ)^p)
  have hi' : Integrable (fun z => |Y z|^p) μ :=
    hi.mono' (hy.abs.pow_const p).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ |Y z|^p)]
      exact hh z)
  refine ⟨hi',(integral_mono hi' hi hh).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add hf.1 hg.1]
  rw [show (4:ℝ) = 2*2 by norm_num,
    mul_pow,mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add hf.2 hg.2).trans ?_) (by positivity)
  have h₁ := pow_le_pow_left₀ hA (le_add_of_nonneg_right hB) p
  have h₂ := pow_le_pow_left₀ hB (le_add_of_nonneg_left hA) p
  have h₃ : (2:ℝ) ≤ 2^p := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃
    (by positivity : 0 ≤ (A+B)^p)]

theorem Moment.interval [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) (hu : b-a ≤ 1)
    (hp : 0 < p) (hA : 0 ≤ A) (X : Z → ℝ → ℝ) (hX : Measurable (uncurry X))
    (h : ∀ t ∈ Ioc a b, Moment μ p (fun z => X z t) A) :
    Moment μ p (fun z => ∫ t in Ioc a b, X z t) A := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  let Y (z) := (Ioc a b).indicator (X z)
  have he (z) : (∫ t, Y z t ∂ν) = ∫ t in Ioc a b, X z t := by
    unfold Y ν
    rw [setIntegral_indicator measurableSet_Ioc,inter_self]
  have hm : Measurable (uncurry Y) := by
    have hh := hX.indicator (measurable_snd (measurableSet_Ioc (a := a) (b := b)))
    exact hh
  have ht (t) : Moment μ p (fun z => Y z t) A := by
    by_cases ht : t ∈ Ioc a b
    · simpa only [Y,indicator_of_mem ht] using h t ht
    · simp only [Moment,Y,indicator_of_not_mem ht,abs_zero,zero_pow hp.ne',integrable_zero,
        integral_zero,true_and]
      positivity
  have hh := average ν hp hA Y hm ht
  simp_rw [he] at hh
  have hv : ν.real univ = b-a := by
    simp [ν,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [hv] at hh
  exact hh.mono (mul_nonneg (sub_nonneg.mpr hab) hA) (mul_le_of_le_one_left hA hu)

def links (M : RealAxis.HeatSymbol) (a b : ℝ) := green M (radiusTime b) - green M (radiusTime a)

theorem links_apply (M : RealAxis.HeatSymbol) (hab : a ≤ b) (f g : UnitTorusL2) :
    ⟪f,links M a b g⟫_ℂ = ∫ t in Ioc a b, ⟪f,connector M t g⟫_ℂ := by
  have hi := (continuous_connector M).intervalIntegrable (μ := volume) a b
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv_green M t) hi
  rw [intervalIntegral.integral_of_le hab] at he
  rw [links,← he,ContinuousLinearMap.integral_apply
    ((continuous_connector M).integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  exact (innerSL ℂ f).integral_comp_comm (((continuous_connector M).clm_apply
    continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self) |>.symm

theorem measured_inner {f g : Z → UnitTorusL2} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z => ⟪f z,g z⟫_ℂ) := by
  have hc : Continuous (fun z : UnitTorusL2 × UnitTorusL2 => ⟪z.1,z.2⟫_ℂ) :=
    continuous_fst.inner continuous_snd
  exact hc.measurable.comp (hf.prodMk hg)

private theorem moment_integral [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (hu : b-a ≤ 1) (hp : 0 < p) (hA : 0 ≤ A) (X : Z → ℝ → ℂ)
    (hc : ∀ z, Continuous (X z)) (hm : ∀ t, Measurable fun z => X z t)
    (h : ∀ t ∈ Ioc a b, Moment μ p (fun z => ‖X z t‖) A) :
    Moment μ p (fun z => ‖∫ t in Ioc a b, X z t‖) A := by
  have hx : Measurable (fun u : ℝ × Z => X u.2 u.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t z => X z t) hc hm
  have hX : Measurable (uncurry X) := hx.comp measurable_swap
  have hY : Measurable (fun z => ‖∫ t in Ioc a b, X z t‖) :=
    (hX.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable.norm
  have he := Moment.interval (μ := μ) hab hu hp hA (fun z t => ‖X z t‖) hX.norm h
  have he' := he.dom zero_le_one hY (fun z => by
    rw [one_mul,abs_of_nonneg (norm_nonneg _)]
    exact (norm_integral_le_integral_norm (X z) (μ := volume.restrict (Ioc a b))).trans
      (le_abs_self _))
  rwa [one_mul] at he'

theorem norm_links [IsProbabilityMeasure μ] (M : RealAxis.HeatSymbol)
    (hab : a ≤ b) (hu : b-a ≤ 1) (hp : 0 < p) (hA : 0 ≤ A)
    {L R : Z → UnitTorusL2} (hl : Measurable L) (hr : Measurable R)
    (h : ∀ t ∈ Ioc a b, Moment μ p (fun z => ‖⟪L z,connector M t (R z)⟫_ℂ‖) A) :
    Moment μ p (fun z => ‖⟪L z,links M a b (R z)⟫_ℂ‖) A := by
  simp_rw [links_apply M hab]
  refine moment_integral hab hu hp hA (fun z t => ⟪L z,connector M t (R z)⟫_ℂ) ?_ ?_ h
  · intro z
    exact continuous_const.inner ((continuous_connector M).clm_apply continuous_const)
  · intro t
    exact measured_inner hl ((connector M t).measurable.comp hr)

end Critical.Shield.Alarm.OffBall.Source.Arc
