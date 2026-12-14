import FixedMass.RareMarkedChartRestriction

/-! Continuous cutoffs from compact physical-chart functions. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def rareCenteredContinuousPeriodization {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) [Fact (0 < L)] {f : Coordinates 4 → E} (hf : Continuous f)
    (hFc : HasCompactSupport f) (hSupp : tsupport f ⊆ rareCenteredOpenCell L) : C(PAMTorus L,E) := by
  refine ⟨f ∘ rareCenteredRepresentative L,(complexHeatProjection_quotient L).continuous_iff.2 ?_⟩
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : torusProjection4 L x ∈ torusProjection4 L '' tsupport f
  · obtain ⟨y,hy,hxy⟩ := hx
    obtain ⟨l,_,hl⟩ := rareCenteredLift_eq_near_support L hSupp hy hxy.symm
    exact ((hf.comp (continuous_id.sub continuous_const)).continuousAt (x := x)).congr_of_eventuallyEq hl
  · exact continuousAt_const.congr_of_eventuallyEq (rareCenteredLift_eq_zero_off_support L hFc hx)

theorem rareCenteredContinuousPeriodization_projection {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) [Fact (0 < L)] {f : Coordinates 4 → E} (hf : Continuous f)
    (hFc : HasCompactSupport f) (hSupp : tsupport f ⊆ rareCenteredOpenCell L)
    {x : Coordinates 4} (hx : x ∈ centeredFundamentalCell4 L) :
    rareCenteredContinuousPeriodization L hf hFc hSupp (torusProjection4 L x) = f x := by
  change f (rareCenteredRepresentative L (torusProjection4 L x)) = f x
  rw [rareCenteredRepresentative_projection L hx]

theorem rareCenteredContinuousPeriodization_smooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : ℝ) [Fact (0 < L)] {f : Coordinates 4 → E} (hf : ContDiff ℝ ∞ f)
    (hFc : HasCompactSupport f) (hSupp : tsupport f ⊆ rareCenteredOpenCell L) :
    rareCenteredContinuousPeriodization L hf.continuous hFc hSupp =
      rareCenteredSmoothPeriodization L hf hFc hSupp := by
  ext x
  rfl

theorem norm_rareCenteredContinuousPeriodization_sub_le
    (L : ℝ) [Fact (0 < L)] {f g : Coordinates 4 → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hFc : HasCompactSupport f) (hGc : HasCompactSupport g)
    (hFs : tsupport f ⊆ rareCenteredOpenCell L) (hGs : tsupport g ⊆ rareCenteredOpenCell L)
    {ε : ℝ} (hε : 0 ≤ ε) (hClose : ∀ x, ‖f x-g x‖ ≤ ε) :
    ‖torusMultiplication (rareCenteredContinuousPeriodization L hf hFc hFs)-
      torusMultiplication (rareCenteredContinuousPeriodization L hg hGc hGs)‖ ≤ ε := by
  let F := rareCenteredContinuousPeriodization L hf hFc hFs
  let G := rareCenteredContinuousPeriodization L hg hGc hGs
  have hM : torusMultiplication F-torusMultiplication G = torusMultiplication (F-G) := by
    ext u : 1
    apply Lp.ext
    filter_upwards [torusMultiplication_coe F u,torusMultiplication_coe G u,
      torusMultiplication_coe (F-G) u,Lp.coeFn_sub (torusMultiplication F u) (torusMultiplication G u)]
      with x hF hG hD hSub
    change (torusMultiplication F u-torusMultiplication G u) x = torusMultiplication (F-G) u x
    rw [hSub,Pi.sub_apply,hF,hG,hD,ContinuousMap.sub_apply,sub_mul]
  rw [hM]
  exact (torusMultiplication_norm_le (F-G)).trans
    ((ContinuousMap.norm_le _ hε).2 fun x => hClose (rareCenteredRepresentative L x))

end FixedMass
