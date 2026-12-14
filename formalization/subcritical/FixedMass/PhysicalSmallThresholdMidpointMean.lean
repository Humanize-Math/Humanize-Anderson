import FixedMass.PhysicalOrdinaryReachedWindow
import FixedMass.PhysicalSmallThresholdClocks
import FixedMass.PhysicalPointMeanScreenedClock

/-! The earlier physical mean and first cumulant at the midpoint cutoff
give the weighted final mean estimate after the actual late changes. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Interval Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem eventually_physicalSmallThreshold_midpoint_mean
    {I : Type*} {l : Filter I} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ α c A a B H rate d z₁ strength Aband Dy M F K : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c) (hA : 0 ≤ A) (ha : 1 < a)
    (hstrength : 0 < strength) (hAband : 0 ≤ Aband) (hDy : 0 ≤ Dy) (hM : 0 ≤ M) (hF : 0 ≤ F)
    {k₀ j₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (ε z u counterterm : I → ℝ) (hε : ∀ i, 0 < ε i)
    (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
    (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius) :
    let L (i : I) := logCutoff (ε i)
    let r₀ (i : I) := c*ε i
    let hr₀ (i : I) := mul_pos hc (hε i)
    let r (i : I) (v : ℝ) := r₀ i*Real.exp v
    let R (i : I) := r i (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let hθ (i : I) := mul_pos hα (sq_pos_of_pos (hR i))
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let mid (i : I) := max 0 (physicalNonlinearPointSplitTime (u i))
    let j (i : I) := screeningClockPrefixIndex t (N i) (mid i)
    let hj (i : I) := screeningClockPrefixIndex_le t (N i) (mid i)
    let qₘ (i : I) := q i ∘ Fin.castLE (hj i)
    let ν (i : I) := physicalScreeningProductLaw P (L i) (qₘ i)
    let Y (i : I) := ordinaryEffectivePath hm (r₀ i)
      (physicalScreeningOnSchedulePrefix m hm (U i) (q i) (hj i)).operator (mid i)
    let Z (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (q i)).operator (u i)
    let V (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningValidOnProduct hm (U i) (qₘ i)).operator (mid i)
    let P₀ (A₁ : ∀ i, Ω × (Fin (N i) → UnitTorusCandidate) → UnitTorusOperator)
        (i : I) (x y : UnitTorus) :=
      ∫ p,(R i)^6*(physicalHeatSmoothedKernel (hθ i) (A₁ i p) (x,y)).re ∂(μ i)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      rate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, ζ i ≤ z i ∧ 0 ≤ physicalNonlinearPointSplitTime (u i)) →
    (∀ᶠ i in l, |physicalNormalizedMean P (L i) m hm (r₀ i) hA strength (ε i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i)) (qₘ i)
      (unitTorusConstantDomain : UnitTorusL2) (counterterm i,mid i)| ≤ Aband*(coupling strength (ε i))^2) →
    (∀ᶠ i in l, ordinaryCumulantNorm 1 (r i (mid i)) (removeCumulantDiagonal (α*cutoffTime (r₀ i) (mid i))
      (physicalRelativeCumulant (ν i) (mul_pos hα (cutoffTime_pos (hr₀ i) (mid i))) (fun _ : Fin 1 ↦ V i)
        physicalMeanEndpointOrder)) ≤ Dy*(1+Real.log (L i))^j₀*(coupling strength (ε i))^2) →
    (∀ᶠ i in l, ∀ x y, |P₀ Z i x y-P₀ Y i x y| ≤ M*((ζ i)^2+(L i)⁻¹)) →
    ∀ᶠ i in l, ∀ x y, dist x y/R i ≤ F*(1+|Real.log (z i)|) →
      |∫ p, (R i)^6*(1+dist x y/R i)^16*(physicalHeatSmoothedKernel (hθ i) (Z i p) (x,y)).re ∂(μ i)|
        ≤ z i/4 := by
  intro L r₀ hr₀ r R hR hθ ζ U μ t mid j hj qₘ ν Y Z V P₀ hWin hData hMean hCumulant hLate
  have ha₂ : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num : (0:ℝ)≤1)).mpr (by norm_num)
  have hb₀ (i : I) : Real.exp (mid i)*(r₀ i) = r i (mid i) := mul_comm _ _
  have hR₀ (i : I) : Real.exp (u i)*(r₀ i) = R i := mul_comm _ _
  have hGeom : ∀ᶠ i in l, ζ i ≤ z i ∧ R i = Real.sqrt 2*(r i (mid i)) ∧
      r i (mid i) ≤ 1 ∧ 2*Real.pi*(r i (mid i)) ≤ 1 ∧ 4*(α*(r i (mid i))^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/R i := by
    filter_upwards [hWin,hData,hL.eventually_ge_atTop (2:ℝ)] with i hW hD hLi
    obtain ⟨_,_,hMT,_,_,_,_,_⟩ := physicalSmallThresholdClocks_bounds ha hLi (hr₀ i) hW.clock_lower hW.clock_upper
    have hMid : mid i = physicalNonlinearPointSplitTime (u i) := max_eq_right hD.2
    have hRatio : R i = Real.sqrt 2*(r i (mid i)) := by
      rw [hMid]
      simpa only [r,R,mul_comm (r₀ i)] using physicalNonlinearPointSplit_radius_mul_sqrt_two (r₀ i) (u i) (hr₀ i)
    have hrUpper : r i (mid i) ≤ R i := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hMT) (hr₀ i).le
    have hrLow : 0 < r i (mid i) := mul_pos (hr₀ i) (Real.exp_pos _)
    have hPer := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show 2*α≤4*α by linarith only [hα]))
      (by norm_num : (0:ℝ)≤2)).trans hW.heat_periodic
    exact ⟨hD.1,hRatio,hrUpper.trans (hW.radius_le_half.trans (by norm_num)),
      (mul_le_mul_of_nonneg_left hrUpper (by positivity)).trans hW.radius_periodic,
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrLow.le hrUpper 2) hα.le)
        (by norm_num)).trans hW.heat_time_small,hPer⟩
  have hGap : ∀ᶠ i in l, ∀ p, physicalScreeningGapAt m hm (mul_pos (hr₀ i) (Real.exp_pos (mid i))) δ
      ((physicalScreeningValidOnProduct hm (U i) (qₘ i)).operator p) := by
    filter_upwards [hWin,hL.eventually_ge_atTop (2:ℝ)] with i hW hLi
    obtain ⟨_,_,hMT,_,_,_,hv,_⟩ := physicalSmallThresholdClocks_bounds ha hLi (hr₀ i) hW.clock_lower hW.clock_upper
    refine hW.gap (j i) (hj i) (mid i) ⟨hv.1,?_⟩
    by_cases h : j i=N i
    · exact hMT.trans_eq (if_pos h).symm
    · exact hv.2.trans_eq (if_neg h).symm
  have h := eventually_physicalScreenedPointMean_of_ordinary_band (fun _ : I ↦ P) φ (fun _ ↦ W)
    hm hδ hα ha₂ hA hstrength hAband hDy hM (N := 1) zero_le_one hF (j := j₀) hk₀
    ε z r₀ mid u counterterm hε hr₀ hL hz N j hj q
    (by simpa only [hR₀,hb₀] using hGeom) (by simpa only [hb₀] using hGap) hMean
    (by simpa only [hb₀] using hCumulant) (by simpa only [hR₀,one_mul,P₀] using hLate)
  simpa only [hR₀] using h

end FixedMass
