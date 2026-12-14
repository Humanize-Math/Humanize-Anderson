import FixedMass.PhysicalArityProfileValidMarks
import FixedMass.PhysicalScreenedClockGap

/-! Identification of a raw physical mass derivative with the same
frozen generator used by the cumulant remainder on valid marks. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalValidMassDerivativeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalArityFullMass_hasDerivAt_frozen_of_validInterval
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r₀ δ θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hδ : 0 < δ) (hθ : 0 < θ)
    (init : ScreeningPotentialSection Ω) (L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
    (k : ℕ) {u v : ℝ} :
    let μ := physicalScreeningProductLaw P L Q
    let U := physicalScreeningValidOnProduct hm init Q
    let raw := physicalScreeningOnProduct m hm init Q
    let r (s : ℝ) := Real.exp s*r₀
    (r v)^2 ≤ (1+δ/2)*(r u)^2 →
    (∀ p, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos u) hr₀) (3*δ) (U.operator p)) →
    ∀ s ∈ Icc u v,
      HasDerivAt (fun w ↦ physicalArityFullMass μ hθ (ordinaryEffectivePath hm r₀ raw.operator w) k)
        (∫ x : Fin k × Bool → UnitTorus,physicalFrozenCumulantGenerator μ hm hr₀ hθ U.operator x s) s := by
  intro μ U raw r hRatio hPost s hs
  let c := δ/(r v)^2
  have hrV : 0 < r v := mul_pos (Real.exp_pos _) hr₀
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos hrV)
  have hGap := physicalScreenedClock_closedInterval_gap hm hr₀ hδ U hRatio hPost
  obtain ⟨D,hD,hLocal⟩ := @ScreeningPotentialSection.exists_local_logScale_bounds
    _ _ U m r₀ u v c hm hr₀ hc hGap
  obtain ⟨d,hd,hUnit,hVb,hHeat⟩ := hLocal s hs
  have h := physicalHeatCumulant_fullMass_hasDerivAt (I := Fin k) μ hm hr₀ hθ hd U.bound_nonneg hD
    U.operator U.operator_norm_le U.operator_measurable hUnit hVb hHeat
  have he : (fun w ↦ physicalArityFullMass μ hθ (ordinaryEffectivePath hm r₀ U.operator w) k) =
      (fun w ↦ physicalArityFullMass μ hθ (ordinaryEffectivePath hm r₀ raw.operator w) k) :=
    funext fun w ↦ physicalArityFullMass_validEffectivePath P L Q hm hθ init w k
  change HasDerivAt (fun w ↦ physicalArityFullMass μ hθ (ordinaryEffectivePath hm r₀ U.operator w) k) _ s at h
  rwa [he] at h

end FixedMass
