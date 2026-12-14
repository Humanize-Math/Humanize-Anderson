import FixedMass.PhysicalMarkedMeanIntervalGenerator
import FixedMass.ProjectedCumulantDuhamel
import FixedMass.CumulantNormTimeIntegral

/-! Projected marked mean Duhamel inequality on an actual fixed
screened interval, at any fixed observation heat time. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
private theorem projectedMarkedMean_duhamel_of_derivative {R t a b : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hab : a ≤ b) (F G Y : ℝ → (Fin 1 → UnitTorus) → ℂ)
    (hFI : Integrable (F a))
    (hYi : Integrable (uncurry Y) (((volume : Measure ℝ).restrict (Ioc a b)).prod volume))
    (hYz : ∀ z, Integrable (fun s => Y s z) ((volume : Measure ℝ).restrict (Ioc a b)))
    (hYEq : ∀ s ∈ Ioc a b, Y s = G s)
    (hDerv : ∀ s ∈ Icc a b, ∀ z, HasDerivAt (fun v => F v z) (G s z) s) :
    let N (E : (Fin 1 → UnitTorus) → ℂ) := scaledCumulantNorm 0 R (removeCumulantDiagonal t E)
    IntegrableOn (fun s => N (G s)) (Ioc a b) ∧ N (F b) ≤ N (F a)+∫ s in Ioc a b,N (G s) := by
  intro N
  let Z := Fin 1 → UnitTorus
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  letI : IsFiniteMeasure ν := ⟨by
    change (volume : Measure ℝ).restrict (Ioc a b) univ < ⊤
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hEq (z : Z) : F b z = F a z+∫ s,Y s z ∂ν := by
    have hae : (fun s => Y s z) =ᵐ[ν] fun s => G s z :=
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun s hs => congrFun (hYEq s hs) z
    have hInt : IntervalIntegrable (fun s => G s z) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((hYz z).congr hae)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hDerv s (by simpa only [uIcc_of_le hab] using hs) z) hInt
    rw [intervalIntegral.integral_of_le hab] at h
    rw [integral_congr_ae hae]
    linear_combination -h
  let κ (z : Z) : ℂ := compactDiagonalProfile4 1 t z
  have hκ : Integrable κ := (compactDiagonalProfile4_integrable_mass 1 ht).1.ofReal
  let E (s : ℝ) (z : Z) := removeCumulantDiagonal t (Y s) z
  have hMass : Integrable (fun s => ∫ z,Y s z) ν := hYi.integral_prod_left
  have hEi : Integrable (uncurry E) (ν.prod volume) := hYi.sub (hMass.mul_prod hκ)
  have hFP : Integrable (removeCumulantDiagonal t (F a)) := hFI.sub (hκ.const_mul (∫ z,F a z))
  have hP := removeCumulantDiagonal_add_integral ν t (F a) (F b) Y hFI hYi hYz hEq
  have hGN : (fun s => N (Y s)) =ᵐ[ν] fun s => N (G s) :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun s hs =>
      congrArg N (hYEq s hs)
  refine ⟨(integrable_scaledCumulantNorm_param ν hR 0 E hEi).congr hGN,?_⟩
  have hN := scaledCumulantNorm_add_integral_le ν hR 0 (removeCumulantDiagonal t (F a))
    (removeCumulantDiagonal t (F b)) E hFP hEi hP
  exact hN.trans_eq (congrArg (N (F a)+·) (integral_congr_ae hGN))

set_option maxHeartbeats 4800000 in
theorem physicalProjectedMarkedMean_add_integral_norm_le {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ R t a b M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (hR : 0 < R) (ht : 0 < t) (hab : a ≤ b) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M) (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hLocal : ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ u) (U ω)‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D)) :
    let J (s : ℝ) (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
    let V := ordinaryEffectivePath hm r₀ U
    let F (s : ℝ) := physicalRelativeCumulant P ht (fun _ : Fin 1 => J s) physicalMeanEndpointOrder
    let G (s : ℝ) := physicalRelativeCumulant P ht
      (fun _ : Fin 1 => physicalMarkedOneGenerator (V s) (J s) (cutoffHeatLog m hr s)) physicalMeanEndpointOrder
    let N (E : (Fin 1 → UnitTorus) → ℂ) := scaledCumulantNorm 0 R (removeCumulantDiagonal t E)
    IntegrableOn (fun s => N (G s)) (Ioc a b) ∧ N (F b) ≤ N (F a)+∫ s in Ioc a b,N (G s) := by
  intro J V F G N
  let Z := Fin 1 → UnitTorus
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  letI : IsFiniteMeasure ν := ⟨by
    change (volume : Measure ℝ).restrict (Ioc a b) univ < ⊤
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let ρ (s : ℝ) : Icc a b := ⟨max a (min b s),le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have hρ : Measurable ρ := ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _).measurable
  have hρEq (s : ℝ) (hs : s ∈ Ioc a b) : (ρ s).1 = s := by
    change max a (min b s) = s
    rw [min_eq_right hs.2,max_eq_right hs.1.le]
  have hScale (s : ℝ) (hs : s ∈ Icc a b) :
      (∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ s)) ∧
      (∀ ω, ‖V s ω‖ ≤ D) ∧ (∀ ω, ‖J s ω‖ ≤ D) ∧ ‖cutoffHeatLog m hr s‖ ≤ D := by
    obtain ⟨d,hd,hI,hV,hJ,hH⟩ := hLocal s hs
    exact ⟨hI s (Metric.mem_ball_self hd),hV s (Metric.mem_ball_self hd),hJ s (Metric.mem_ball_self hd),
      hH s (Metric.mem_ball_self hd)⟩
  let Y (s : ℝ) (z : Z) := G (ρ s).1 z
  have hYm := measurable_physicalMarkedMeanFrozenGenerator_closedInterval (a := a) (b := b)
    P hm hr ht hM U hU hApply (fun s hs => (hScale s hs).1)
  have hY : Measurable (uncurry Y) := by
    change Measurable ((fun q : Icc a b × Z => physicalMarkedMeanFrozenGeneratorAt P hm hr ht U q.1.1 q.2) ∘
      (fun q : ℝ × Z => (ρ q.1,q.2)))
    exact hYm.comp ((hρ.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨B,hB,hGen⟩ := exists_norm_physicalMarkedMeanFrozenGenerator_le P hm hr ht
  let B₀ := B*D^3
  have hYb (s : ℝ) (z : Z) : ‖Y s z‖ ≤ B₀ := by
    have hu := (ρ s).2
    exact hGen hD U (ρ s).1 (hScale _ hu).2.1 (hScale _ hu).2.2.1 (hScale _ hu).2.2.2 z
  have hYi : Integrable (uncurry Y) (ν.prod volume) :=
    (integrable_const B₀).mono' hY.aestronglyMeasurable (.of_forall fun q => hYb q.1 q.2)
  have hYz (z : Z) : Integrable (fun s => Y s z) ν :=
    (integrable_const B₀).mono' (hY.comp (show Measurable (fun s : ℝ => (s,z)) from measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun s => hYb s z)
  have hJa (f : UnitTorusL2) : Measurable (fun ω => J a ω f) := by
    change Measurable (fun ω => effectiveMarked (cutoffGreenLog m hm r₀ a) (U ω) f)
    rw [cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr a)]
    exact measurable_effectiveMarked_total_apply U hM hU hApply m (cutoffTime r₀ a) hm (cutoffTime_pos hr a) f
  obtain ⟨hFm,BF,hFb⟩ := physicalRelativeCumulant_measurable_bounded P ht hD (fun _ : Fin 1 => J a)
    physicalMeanEndpointOrder (fun _ => hJa) (fun _ => (hScale a ⟨le_rfl,hab⟩).2.2.1)
  have hFI : Integrable (F a) := (integrable_const BF).mono' hFm.aestronglyMeasurable (.of_forall hFb)
  have hDerv (s : ℝ) (hs : s ∈ Icc a b) (z : Z) : HasDerivAt (fun v => F v z) (G s z) s := by
    obtain ⟨d,hd,hI,hV,hJ,hH⟩ := hLocal s hs
    exact physicalMarkedMean_heat_hasDerivAt_frozen P hm hr ht hd hM hD U hU hApply hI hV hJ hH z
  exact projectedMarkedMean_duhamel_of_derivative hR ht hab F G Y hFI hYi hYz
    (fun s hs => congrArg G (hρEq s hs)) hDerv

end FixedMass
