import Critical.AlarmTransportHeat

/-! Give the relative L² marginals explicit physical representatives.
The column and its autocorrelation are continuous after heating, so
point evaluation is used only on the space of continuous functions. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 920000

def profileC (u : UnitTorusL2) : C(UnitTorus,ℂ) :=
  ⟨fun x => ⟪torusTranslationIsometry x u,u⟫_ℂ,
    (continuous_unitTorusTranslation u).inner continuous_const⟩

theorem profileC_norm (u : UnitTorusL2) : ‖profileC u‖ ≤ ‖u‖^2 := by
  apply (ContinuousMap.norm_le _ (sq_nonneg _)).mpr
  intro x
  exact (norm_inner_le_norm (𝕜 := ℂ) (torusTranslationIsometry x u) u).trans_eq
    (by rw [LinearIsometryEquiv.norm_map,sq])

theorem profileC_cont : Continuous profileC := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun v => (‖v‖+‖u‖)*‖v-u‖) (𝓝 u) (𝓝 0) := by
    simpa using (show Continuous (fun v => (‖v‖+‖u‖)*‖v-u‖) by fun_prop).tendsto u
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_) ht
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  let T := torusTranslationIsometry x
  have he : (profileC v - profileC u) x = ⟪T v,v-u⟫_ℂ + ⟪T (v-u),u⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right,ContinuousMap.sub_apply]
    change ⟪T v,v⟫_ℂ - ⟪T u,u⟫_ℂ = _
    abel
  rw [he,add_mul,mul_comm ‖u‖]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  · exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem profileC_L2 (u : UnitTorusL2) :
    ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℂ (profileC u) = auto u := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus)
    (profileC u)).trans (correlation_ae u u).symm

theorem profileC_eq (u : UnitTorusL2) {F : UnitTorus → ℂ}
    (hu : ⇑u =ᵐ[(volume : Measure UnitTorus)] F) (x : UnitTorus) :
    profileC u x = ∫ y, F y * conj (F (y-x)) := by
  change ⟪torusTranslationIsometry x u,u⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  have hm : MeasurePreserving (fun z : UnitTorus => z-x) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-x))
  filter_upwards [hu,torusTranslationIsometry_coe x u,hm.quasiMeasurePreserving.ae hu]
    with y hy ht h
  rw [ht,hy,h,RCLike.inner_apply]

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

theorem profileC_average {u : Z → UnitTorusL2} (hm : Measurable u)
    {A : ℝ} (hb : ∀ z, ‖u z‖ ≤ A)
    {w : Z → ℝ} (hw : Measurable w) {B : ℝ} (hc : ∀ z, |w z| ≤ B) :
    ⇑(∫ z, (w z:ℂ) • auto (u z) ∂μ) =ᵐ[(volume : Measure UnitTorus)]
      fun x => ∫ z, (w z:ℂ) * profileC (u z) x ∂μ := by
  let F (z : Z) := (w z:ℂ) • profileC (u z)
  have hi : Integrable F μ := by
    refine (integrable_const (B*A^2)).mono'
      ((Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable.smul
        (profileC_cont.comp_aestronglyMeasurable hm.aestronglyMeasurable))
      (.of_forall fun z => ?_)
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hc z) ((profileC_norm _).trans (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2))
      (norm_nonneg _) ((abs_nonneg _).trans (hc z))
  let T := ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℂ (E := ℂ)
  have he : T (∫ z, F z ∂μ) = ∫ z, (w z:ℂ) • auto (u z) ∂μ := by
    rw [← T.integral_comp_comm hi]
    simp only [F,T,map_smul,profileC_L2]
  rw [← he]
  refine (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus)
    (∫ z, F z ∂μ)).trans (.of_forall fun x => ?_)
  exact ((ContinuousMap.evalCLM ℂ x).integral_comp_comm hi).symm

end Critical.Shield.Alarm.Mass
