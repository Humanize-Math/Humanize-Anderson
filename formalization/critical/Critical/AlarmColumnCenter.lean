import Critical.AlarmColumnFubini
import Critical.AlarmMoveKernel

/-! The spatial mean of the centered column vanishes at every point.
The tape law is used before taking expectations, retaining the shared
constant mode of the original sample. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set Function Seed Method Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance columnCenterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance columnCenterProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance columnCenterTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 690000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V : Z → UnitTorusOperator}

theorem Observable.center_point (h : Observable V) (x : ℝ)
    (ht : ∀ p : UnitTorus, (∫ z, evaluation μ V x z p ∂μ) = ∫ z, evaluation μ V x z 0 ∂μ)
    (p : UnitTorus) : (∫ z, evaluation μ V x z p ∂μ) = 0 := by
  obtain ⟨B,hB,hb⟩ := h.eval_bound μ x
  have hi : Integrable (Function.uncurry (evaluation μ V x))
      (μ.prod (volume : Measure UnitTorus)) :=
    (integrable_const B).mono' (h.eval_meas μ x).aestronglyMeasurable
      (.of_forall fun z => hb _ _)
  have he := integral_integral_swap hi
  simp_rw [ht,h.evaluation_integral μ x] at he
  rw [integral_const,measureReal_univ_eq_one,one_smul] at he
  obtain ⟨C,hc⟩ := h.bound
  have hm : Measurable (Kernel.constant V) :=
    Complex.continuous_re.measurable.comp ((innerSL ℂ unitVector).measurable.comp h.meas)
  have hu : Integrable (Kernel.constant V) μ := by
    refine (integrable_const C).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
    have hv : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm unitVector _).trans
      (by rw [hv,one_mul]; exact ((V z).le_opNorm _).trans (by rw [hv,mul_one]; exact hc z)))
  rw [ht,← he,integral_complex_ofReal]
  unfold centeredMode
  rw [integral_sub hu (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul,sub_self,Complex.ofReal_zero]

theorem translate_unit (a : UnitTorus) : torusTranslationIsometry a unitVector = unitVector := by
  apply Lp.ext
  have hm : MeasurePreserving (fun z : UnitTorus => z-a) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-a))
  filter_upwards [torusTranslationIsometry_coe a unitVector,
      hm.quasiMeasurePreserving.ae unit_ae,unit_ae] with x hx hy hz
  exact hx.trans (hy.trans hz.symm)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)

theorem tape_center {V : Space Ω → UnitTorusOperator} (h : Observable V)
    (T : Tape j → UnitTorusOperator) (hm : ∀ f, Measurable (fun u => T u f))
    (hv : ∀ z, V z = T (m.data W φ i r j z))
    (hc : ∀ a u f, T (move a u) (torusTranslationIsometry a f) =
      torusTranslationIsometry a (T u f))
    (x : ℝ) (p : UnitTorus) : (∫ z, evaluation (supply P) V x z p ∂(supply P)) = 0 := by
  let D := m.data W φ i r j
  let ν := (supply P).map D
  let c := Complex.ofReal (∫ z, Kernel.constant V z ∂(supply P))
  have hs : 0 < radiusTime x/8 := by have := pos x; positivity
  let f (y : UnitTorus) (u : Tape j) := unitHeat hs (T u unitVector - c • unitVector) y
  have hf (y : UnitTorus) : Measurable (f y) :=
    (innerSL ℂ (physicalHeatVector hs y)).measurable.comp ((hm _).sub measurable_const)
  have he (y : UnitTorus) (z : Space Ω) : evaluation (supply P) V x z y = f y (D z) := by
    unfold evaluation centeredColumn
    rw [hv]
  have pl : MeasurePreserving D (supply P) ν := ⟨m.data_measurable W φ i r j,rfl⟩
  apply h.center_point x _ p
  intro y
  have pr : MeasurePreserving (move y ∘ D) (supply P) ν :=
    (tape_preserving W φ i m r j y).comp pl
  have hh : (∫ z, f y (D z) ∂(supply P)) = ∫ z, f y (move y (D z)) ∂(supply P) := by
    refine (integral_map pl.measurable.aemeasurable (hf y).aestronglyMeasurable).symm.trans ?_
    have ht := integral_map (μ := supply P) pr.measurable.aemeasurable (hf y).aestronglyMeasurable
    rw [pr.map_eq] at ht
    exact ht
  simp_rw [he]
  rw [hh]
  apply integral_congr_ae
  filter_upwards with z
  have ht := hc y (D z) unitVector
  rw [translate_unit] at ht
  change ⟪physicalHeatVector hs y,T (move y (D z)) unitVector - c • unitVector⟫_ℂ =
    ⟪physicalHeatVector hs 0,T (D z) unitVector - c • unitVector⟫_ℂ
  rw [← (torusTranslationIsometry y).inner_map_map (physicalHeatVector hs 0),
    physicalHeatVector_translate,add_zero,map_sub,map_smul,translate_unit,ht]

end Critical.Shield.Alarm.Mass
