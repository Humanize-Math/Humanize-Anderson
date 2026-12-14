import FixedMass.PhysicalNonlinearEarlyPointPullback
import FixedMass.PhysicalPointPrefixDifferenceLaw
import FixedMass.PhysicalNonlinearFrozenMoments

/-! The exact same-sample two-point increment can be translated
from an anchored early estimate at its actual logarithmic clocks. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem measureReal_centered_physicalClockPointDifference_translate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m B ε R θ r₀ : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hθ : 0 < θ) (hr₀ : 0 < r₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (j : Bool → ℕ) (hj : ∀ i, j i ≤ n) (clock : Bool → ℝ)
    (x y : UnitTorus) (a : ℝ) :
    let ξ := φ.sample W ε
    let U₀ := clampedScreeningInitial hB strength ε C ξ (φ.measurable_sample W ε)
    let μ := physicalScreeningProductLaw P L q
    let V (i : Bool) (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      ordinaryEffectivePath hm r₀ ((physicalScreeningOnSchedulePrefix m hm U₀ q (hj i)).operator) (clock i) ω
    let X (i : Bool) (u v : UnitTorus) (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      R^6*(physicalHeatSmoothedKernel hθ (V i ω) (u,v)).re
    let Y (u v : UnitTorus) (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      centeredKernelStatistic μ (X true u v) ω-centeredKernelStatistic μ (X false u v) ω
    μ.real {ω | a < |Y x y ω|} = μ.real {ω | a < |Y 0 (y-x) ω|} := by
  intro ξ U₀ μ V X Y
  let r (i : Bool) := r₀*Real.exp (clock i)
  let hr (i : Bool) := mul_pos hr₀ (Real.exp_pos (clock i))
  have h := measureReal_centered_physicalPrefixPointDifference_translate (R := R)
    hm hB hε hθ φ W strength C L q j hj r hr x y a
  simpa only [Y,X,V,r,ordinaryEffectivePath_eq_at_logRadius hm hr₀] using h

end FixedMass
