import FixedMass.PhysicalMarkedMeanDuhamel
import FixedMass.PhysicalMarkedMeanValidGenerator
import FixedMass.PhysicalMarkedScreeningFlowGap
import FixedMass.CumulantIntervalEnvelope

/-! Projected marked mean transport on a genuine Gaussian--Poisson
prefix with a uniform lower form on the active interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
theorem exists_validProjectedMarkedMeanInterval_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ ε Bclamp : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hCl : 0 ≤ Bclamp)
      (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
      {a b T c : ℝ} (hab : a ≤ b) (hbT : b ≤ T) (hc : 0 < c) (D : ℝ → ℝ),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningValidOnProduct hm (clampedScreeningInitial hCl strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)) q
      let r (s : ℝ) := r₀*Real.exp s
      let ht (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let hT := mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos T)))
      let V := ordinaryEffectivePath hm r₀ U.operator
      let J (s : ℝ) (ω : Ω × (Fin n → UnitTorusCandidate)) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator ω)
      let F (s : ℝ) := physicalRelativeCumulant μ hT (fun _ : Fin 1 => J s) physicalMeanEndpointOrder
      let A (s : ℝ) (F : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator) (z : UnitTorus × UnitTorus) :=
        ∫ ω,physicalHeatSmoothedKernel (ht s) (F ω) z ∂μ
      let C (s : ℝ) (F G : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator) :=
        physicalRelativeCumulant μ (ht s) (![F,G] : Fin 2 → _) coarseCovarianceOrder
      let N (E : (Fin 1 → UnitTorus) → ℂ) := scaledCumulantNorm 0 (r T) (removeCumulantDiagonal (α*(r T)^2) E)
      r T ≤ 1 →
      (∀ s ∈ Icc a b, ∀ ω (f : UnitTorusDomain), c*‖(f : UnitTorusL2)‖^2 ≤
        (⟪(f : UnitTorusL2),screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s) (U.operator ω) f⟫_ℂ).re) →
      IntegrableOn D (Ioc a b) →
      (∀ s ∈ Ioo a b, scaledCumulantNorm (-2) (r s) (C s (J s) (V s))+
        scaledCumulantNorm (-2) (r s) (C s (V s) (J s))+
        2*scaledCumulantNorm 0 (r s) (meanRelativeKernel (A s (J s)))*
          ordinaryCumulantNorm 1 (r s) (meanRelativeKernel (A s (V s))) ≤ D s) →
      N (F b) ≤ N (F a)+B*∫ s in Ioc a b,Real.exp (-2*(T-s))*D s := by
  obtain ⟨B,hB,h⟩ := exists_validProjectedMarkedMeanGenerator_le hα hα'
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ φ W m r₀ ε Bclamp hm hr₀ hε hCl strength counterterm L n q a b T c hab hbT hc D
    μ U r ht hT V J F A C N hR hGap hDI hBound
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  obtain ⟨M,hM,hLocal⟩ := U.exists_local_marked_logScale_bounds hm hr₀ hc hGap
  have hrT : 0 < r T := mul_pos hr₀ (Real.exp_pos _)
  let G := physicalMarkedMeanFrozenGeneratorAt μ hm hr₀ hT U.operator
  have hDuhamel := physicalProjectedMarkedMean_add_integral_norm_le μ hm hr₀ hrT hT hab U.bound_nonneg hM
    U.operator U.operator_norm_le U.operator_measurable hLocal
  have hDG : IntegrableOn (fun s => N (G s)) (Ioc a b) := hDuhamel.1
  have hDF : N (F b) ≤ N (F a)+∫ s in Ioc a b,N (G s) := hDuhamel.2
  refine cumulantIntervalEnvelope_le (T := T) (C := B) hab (fun s => N (G s)) D hDG hDI hDF ?_
  intro s hs
  have hsT : s < T := hs.2.trans_le hbT
  have hrR : r s < r T := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hsT) hr₀
  have hr₁ : r s ≤ 1 := hrR.le.trans hR
  obtain ⟨d,hd,hI,hV,hJ,hH⟩ := hLocal s ⟨hs.1.le,hs.2.le⟩
  have hh := h φ W hm hr₀ hε hCl strength counterterm L q hd hM hrR hr₁ hI hV hJ hH
  have hDecay : (r s/r T)^2 = Real.exp (-2*(T-s)) := by
    dsimp only [r]
    rw [mul_div_mul_left _ _ hr₀.ne',← Real.exp_sub,← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  change N (G s) ≤ _ at hh
  rw [hDecay] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hBound s hs) (mul_nonneg hB (Real.exp_nonneg _)))

end FixedMass
