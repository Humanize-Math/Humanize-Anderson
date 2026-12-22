import Critical.AnnulusProjectSource
import Critical.AlarmOffScope

/-! A fresh Gaussian coordinate can realize the independent uniform
draw needed to recover an arbitrary earlier source from its tape. -/
noncomputable section
namespace Critical.Sampling
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
set_option maxHeartbeats 320000

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem coin_sample : MeasurePreserving (quantile μ) coin μ := by
  let k := Kernel.const Unit μ
  have hh : k () = μ := Kernel.const_apply _ _
  rw [← hh]
  exact ⟨(measurable_quantile k).comp (measurable_const.prodMk measurable_id),quantile_law k ()⟩

omit [IsProbabilityMeasure μ] in
theorem quantile_monotone {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hle : u ≤ v) : quantile μ u ≤ quantile μ v :=
  (quantile_le μ hu _).mpr (hle.trans ((quantile_le μ hv _).mp le_rfl))

theorem coin_inverse [NoAtoms μ] {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    distFn μ (quantile μ u) = u := by
  have he := (quantile_le μ hu (quantile μ u)).mp le_rfl
  refine le_antisymm (le_of_not_gt fun h => ?_) he
  let v := distFn μ (quantile μ u)
  have hv : v ≤ 1 := condCDF_le_one _ _ _
  have hs : Ioo u v ⊆ quantile μ ⁻¹' {quantile μ u} := by
    intro x hx
    have h₀ : x ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans hx.1,hx.2.trans_le hv⟩
    exact le_antisymm ((quantile_le μ h₀ _).mpr hx.2.le) (quantile_monotone μ hu h₀ hx.1.le)
  have hh := measure_mono (μ:=coin) hs
  have hz : coin (quantile μ ⁻¹' {quantile μ u}) = 0 := by
    rw [(coin_sample μ).measure_preimage (measurableSet_singleton _).nullMeasurableSet,
      measure_singleton]
  rw [hz,coin,Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left
    (Ioo_subset_Ioo hu.1.le hv),Real.volume_Ioo] at hh
  exact not_lt_of_ge hh (ENNReal.ofReal_pos.mpr (sub_pos.mpr h))

theorem coin_draw [NoAtoms μ] : MeasurePreserving (distFn μ) μ coin := by
  have hm := (distFn μ).mono.measurable
  refine ⟨hm,?_⟩
  have hh : (distFn μ ∘ quantile μ) =ᵐ[coin] id := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u hu
    exact coin_inverse μ hu
  exact (congrArg (fun Q => Measure.map (distFn μ) Q) (coin_sample μ).map_eq.symm).trans
    ((Measure.map_map hm (coin_sample μ).measurable).trans
      ((Measure.map_congr hh).trans Measure.map_id))

end Critical.Sampling

