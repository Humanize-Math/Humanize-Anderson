import FixedMass.RarePhysicalOuterTest
import FixedMass.PhysicalNonlinearCoarseBridge

/-! Applying physical heat to a compact chart probe is precisely the
periodic heat profile appearing in the coarse linear estimate. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance rarePhysicalOuterHeatUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem coarseRealHeatConvolution_centeredPeriodization (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 0 < s)
    {f : Coordinates 4 → ℝ} (hf : Continuous f) (hFc : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) :
    coarseRealHeatConvolution s hs (rareCenteredContinuousPeriodization L hf hFc hSupp) =
      coarsePeriodicHeatProfileContinuous hs f hf.measurable (hf.integrable_of_hasCompactSupport hFc) := by
  have hL : 0 < L := Fact.out
  ext x
  let F (y : Coordinates 4) := compactTorusHeat4 L s (x-torusProjection4 L y)*f y
  let K := centeredFundamentalCell4 L
  have hK : MeasurableSet K := centeredFundamentalCell4_measurable L
  have hR := rareCenteredRepresentative_measurePreserving L
  have hF : Measurable F :=
    ((compactTorusHeat4_measurable L s).comp
      (measurable_const.sub (torusProjection4_measurePreserving L).measurable)).mul hf.measurable
  have hEq : (fun y : PAMTorus L ↦ compactTorusHeat4 L s (x-y)*
      rareCenteredContinuousPeriodization L hf hFc hSupp y) = F ∘ rareCenteredRepresentative L := by
    funext y
    change compactTorusHeat4 L s (x-y)*f (rareCenteredRepresentative L y) =
      compactTorusHeat4 L s (x-torusProjection4 L (rareCenteredRepresentative L y))*f (rareCenteredRepresentative L y)
    rw [torusProjection4_rareCenteredRepresentative]
  rw [coarseRealHeatConvolution_apply]
  change (∫ y : PAMTorus L, compactTorusHeat4 L s (x-y)*
    rareCenteredContinuousPeriodization L hf hFc hSupp y) = ∫ y,F y
  rw [hEq]
  have hMap := integral_map hR.measurable.aemeasurable
    (hF.aestronglyMeasurable (μ := Measure.map (rareCenteredRepresentative L) (volume : Measure (PAMTorus L))))
  change (∫ y,F y ∂Measure.map (rareCenteredRepresentative L) (volume : Measure (PAMTorus L))) =
    (∫ y,F (rareCenteredRepresentative L y)) at hMap
  change (∫ y,F (rareCenteredRepresentative L y)) = ∫ y,F y
  rw [← hMap,hR.map_eq,← integral_indicator hK]
  apply integral_congr_ae
  refine .of_forall fun y ↦ ?_
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]
  · have hy' : y ∉ tsupport f := by
      intro hz
      apply hy
      intro i hi
      have hh := hSupp hz i hi
      exact ⟨hh.1.le,hh.2⟩
    have hfy : f y = 0 := not_ne_iff.mp (fun hn ↦ hy' (subset_tsupport _ hn))
    rw [indicator_of_not_mem hy]
    simp only [F,hfy,mul_zero]

set_option maxHeartbeats 1900000 in
theorem unitCoarseResidualHeatTest_rarePhysicalOuterTest {r s : ℝ} [Fact (0 < (1:ℝ)/r)]
    (hr : 0 < r) (hs : 0 < s) {f : Coordinates 4 → ℝ} (hf : Continuous f) (hFc : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell (1/r)) :
    unitCoarseResidualHeatTest (r^2*s) (rarePhysicalOuterTest (1/r) hf hFc hSupp) =
      ((1:ℝ)/r) • unitCoarseDilatedHeatProfile (r := r) hs f hf.measurable
        (hf.integrable_of_hasCompactSupport hFc) := by
  let F := rareCenteredContinuousPeriodization (1/r) hf hFc hSupp
  have hTest : rarePhysicalOuterTest (1/r) hf hFc hSupp = ((1:ℝ)/r) • unitCoarseDilatedTest F := by
    ext x
    rfl
  have hHeat (a : ℝ) (g : C(UnitTorus, ℝ)) (h : 0 < a) (c : ℝ) :
      coarseRealHeatConvolution a h (c • g) = c • coarseRealHeatConvolution a h g := by
    ext x
    rw [coarseRealHeatConvolution_apply,ContinuousMap.smul_apply,coarseRealHeatConvolution_apply]
    change (∫ y : UnitTorus, compactTorusHeat4 1 a (x-y)*(c*g y)) =
      c*(∫ y : UnitTorus, compactTorusHeat4 1 a (x-y)*g y)
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  rw [hTest,unitCoarseResidualHeatTest,dif_pos (mul_pos (sq_pos_of_pos hr) hs),hHeat,
    coarseRealHeatConvolution_unit_dilation hr hs]
  dsimp only [F,unitCoarseDilatedHeatProfile]
  rw [coarseRealHeatConvolution_centeredPeriodization (1/r) hs hf hFc hSupp]

end FixedMass
