import FixedMass.PhysicalThirdDefectIntervalSource
import FixedMass.CumulantNormTimeIntegral

/-! Weighted Duhamel inequality for the actual third cumulant minus the
principal tree on a fixed screened interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalThirdDefectAtHeat_weighted_duhamel {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t a b M D R : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hR : 0 < R) (hab : a ≤ b)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hLocal : ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω*cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D)) :
    let F := physicalThirdDefectAtHeat P (r₀ := r₀) hm ht U
    let G := physicalThirdDefectSourceAtHeat P hm hr ht U
    (∀ z, F b z = F a z+∫ s in Ioc a b,G s z) ∧
      IntegrableOn (fun s ↦ ordinaryCumulantNorm 3 R (G s)) (Ioc a b) ∧
      ordinaryCumulantNorm 3 R (F b) ≤ ordinaryCumulantNorm 3 R (F a) +
        ∫ s in Ioc a b,ordinaryCumulantNorm 3 R (G s) := by
  intro F G
  let Z := Fin 5 → UnitTorus
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ρ (s : ℝ) : Icc a b := ⟨max a (min b s),le_max_left _ _,max_le hab (min_le_left _ _)⟩
  let Y (s : ℝ) (z : Z) := G (ρ s).1 z
  have hρ : Measurable ρ :=
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _).measurable
  have hρEq (s : ℝ) (hs : s ∈ Ioc a b) : (ρ s).1 = s := by
    change max a (min b s) = s
    rw [min_eq_right hs.2,max_eq_right hs.1.le]
  obtain ⟨hYm,C,hC,hCb⟩ := physicalThirdDefectSourceAtHeat_closedInterval_measurable_bounded
    P hm hr ht hM hD U hU hApply hLocal
  have hY : Measurable (uncurry Y) := by
    change Measurable ((fun z : Icc a b × Z ↦ G z.1.1 z.2) ∘ fun z : ℝ × Z ↦ (ρ z.1,z.2))
    exact hYm.comp ((hρ.comp measurable_fst).prodMk measurable_snd)
  have hYB (s : ℝ) (z : Z) : ‖Y s z‖ ≤ C := hCb (ρ s,z)
  have hYI : Integrable (uncurry Y) (μ.prod volume) :=
    (integrable_const C).mono' hY.aestronglyMeasurable (.of_forall fun z ↦ hYB z.1 z.2)
  have hPoint (z : Z) : Integrable (fun s ↦ Y s z) μ :=
    (integrable_const C).mono' (hY.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun s ↦ hYB s z)
  have hDeriv (s : ℝ) (hs : s ∈ Icc a b) (z : Z) : HasDerivAt (fun u ↦ F u z) (G s z) s := by
    obtain ⟨d,hd,hU',hV',hT'⟩ := hLocal s hs
    have h := physicalThirdDefectAtHeat_hasDerivAt P hm hr ht hd hM hD U hU hApply hU' hV' hT' z
    convert h using 1
    dsimp only [G,physicalThirdDefectSourceAtHeat]
    rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
    unfold physicalRelativeCumulant
    ring
  have hEqG (z : Z) : F b z = F a z+(∫ s in Ioc a b,G s z) := by
    have hae : (fun s ↦ Y s z) =ᵐ[μ] fun s ↦ G s z := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
      exact congrArg (fun u ↦ G u z) (hρEq s hs)
    have hInt : IntervalIntegrable (fun s ↦ G s z) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((hPoint z).congr hae)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hDeriv s (by simpa only [uIcc_of_le hab] using hs) z) hInt
    rw [intervalIntegral.integral_of_le hab] at h
    linear_combination -h
  refine ⟨hEqG,?_,?_⟩
  · have hh := integrable_scaledCumulantNorm_param μ hR (4-2*(3:ℤ)) Y hYI
    refine hh.congr ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
    exact congrArg (fun u ↦ ordinaryCumulantNorm 3 R (G u)) (hρEq s hs)
  · obtain ⟨d,hd,hU',hV',_⟩ := hLocal a ⟨le_rfl,hab⟩
    have ha : a ∈ Metric.ball a d := Metric.mem_ball_self hd
    let V := ordinaryEffectivePath hm r₀ U
    have hVm := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hU' a ha)
    obtain ⟨hFm,A,hAb⟩ := physicalRelativeCumulant_measurable_bounded P ht hD
      (fun _ : Fin 3 ↦ V a) taggedThirdCompleteEndpointOrder4.symm (fun _ ↦ hVm) (fun _ ↦ hV' a ha)
    have hFa : Integrable (F a) := by
      have hI := (integrable_const (μ := (volume : Measure Z)) A).mono'
        hFm.aestronglyMeasurable (.of_forall hAb)
      have hW := (physicalThirdTree_joint_continuous hr ht).1.comp
        ((continuous_const (y := a)).prodMk (continuous_id : Continuous (id : Z → Z)))
      exact hI.sub ((hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
    have hEq (z : Z) : F b z = F a z+∫ s,Y s z ∂μ := by
      rw [hEqG z]
      apply congrArg (F a z+·)
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        (congrArg (fun u ↦ G u z) (hρEq s hs)).symm
    have h := scaledCumulantNorm_add_integral_le μ hR (4-2*(3:ℤ)) (F a) (F b) Y hFa hYI hEq
    change ordinaryCumulantNorm 3 R (F b) ≤ ordinaryCumulantNorm 3 R (F a) +
      ∫ s in Ioc a b,ordinaryCumulantNorm 3 R (Y s) at h
    have hTime : (∫ s in Ioc a b,ordinaryCumulantNorm 3 R (Y s)) =
        ∫ s in Ioc a b,ordinaryCumulantNorm 3 R (G s) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        congrArg (fun u ↦ ordinaryCumulantNorm 3 R (G u)) (hρEq s hs)
    rw [hTime] at h
    exact h

end FixedMass
